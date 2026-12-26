"""Comprehensive unit & cross-verification tests for `studies/marks-identifiability/`.

Run via:
  python3 -B -m unittest discover -v -s studies/marks-identifiability/tests
"""
from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
STUDY = HERE.parent
SRC = STUDY / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from appellate_citations import (  # noqa: E402
    DIVIDED_RE,
    MARKS_RE,
    SCT_START_RE,
    US_START_RE,
    extract_window_keys,
    is_marks_discussion,
    link_opinions_to_universe,
    marks_match_spans,
    truncate_lead_text,
)
from certifier_eval import (  # noqa: E402
    cert_marks_subset,
    cert_over_c,
    cert_rule_separation,
    check_table_nested,
    consistent_completions,
    essential_indices,
    eval_full_votes3,
    eval_plain_refusal,
    eval_shared_agreement,
    evaluate_single_case,
    evaluate_tier1,
    inclusion_minimal_resolving_subsets,
    least_resolving_set_check,
    min_resolving_subsets,
    min_resolving_subsets_marks,
    resolves,
)
from combinatorics import (  # noqa: E402
    classify_regime,
    lineup_counts_bruteforce,
    lineup_counts_ie,
    lineups_u55,
    valid_lineups,
)
from scdb_census import (  # noqa: E402
    build_global_key_index,
    reconstruct_side_D,
    reconstruct_side_S,
)
from sensitivity_v2 import (  # noqa: E402
    build_sensitivity_v2,
    check_theorem_2b_finite_regression,
    run_enumeration_timing_benchmark,
)


class TestCombinatorics(unittest.TestCase):
    def test_universe_counts_and_u55_replication(self) -> None:
        u_all = valid_lineups((5, 6, 7, 8, 9))
        u_9 = valid_lineups((9,))
        u_55 = lineups_u55()
        self.assertEqual(len(u_all), 241)
        self.assertEqual(len(u_9), 112)
        self.assertEqual(len(u_55), 55)

        tot = sub = conf = 0
        for w, d, q in u_55:
            c = lineup_counts_ie(w, d, q, require_far=True, include_singleton_v0=True)
            tot += c["total_spaces"]
            sub += c["subset_defined"]
            conf += c["binary_conflicts"]
        self.assertEqual((tot, sub, conf), (268656, 9868, 6128))

        # Verify unweighted U_all_5_9 exact Fraction baseline matches Stage 1 freeze
        rates = []
        for w, d, q in u_all:
            c = lineup_counts_ie(w, d, q, require_far=True, include_singleton_v0=True)
            rates.append(Fraction(c["binary_conflicts"], c["subset_defined"]))
        mean_unw = sum(rates, Fraction(0)) / len(rates)
        self.assertAlmostEqual(float(mean_unw), 0.3738798674872659, places=14)
        self.assertAlmostEqual(float(mean_unw / 2), 0.18693993374363296, places=14)

    def test_ie_matches_bruteforce_small_lineups(self) -> None:
        tested = 0
        for w, d, q in valid_lineups((5, 6, 7, 8, 9)):
            for req_far in (True, False):
                n_pat = (1 << len(w)) - 1 + (1 << len(d)) if req_far else (1 << (len(w) + len(d)))
                if n_pat - 1 > 14:
                    continue
                for inc_v0 in (True, False):
                    ie = lineup_counts_ie(w, d, q, require_far=req_far, include_singleton_v0=inc_v0)
                    bf = lineup_counts_bruteforce(w, d, q, require_far=req_far, include_singleton_v0=inc_v0)
                    self.assertEqual(ie, bf, f"Mismatch on {w}|{d} far={req_far} v0={inc_v0}")
                    tested += 1
        self.assertGreater(tested, 80)

    def test_regime_classification_parity_and_d1_d2(self) -> None:
        self.assertEqual(classify_regime((4, 1), (4,), 5)["sub_regime"], "A")
        self.assertEqual(classify_regime((4, 1), (2, 2), 5)["sub_regime"], "B")
        self.assertEqual(classify_regime((3, 2, 1), (3,), 5)["sub_regime"], "C1")
        self.assertEqual(classify_regime((4, 3, 2), (), 5)["sub_regime"], "C2")
        self.assertEqual(classify_regime((4, 1), (3,), 5)["sub_regime"], "D1")
        self.assertEqual(classify_regime((3, 3), (2,), 5)["sub_regime"], "D2")
        self.assertFalse(classify_regime((4, 1), (3,), 5)["monotone_non_identifiable_3val"])
        self.assertTrue(classify_regime((3, 3), (2,), 5)["monotone_non_identifiable_3val"])


class TestSCDBAndCollisions(unittest.TestCase):
    def test_symmetric_coauthor_and_cycle_handling(self) -> None:
        # Lead 101 co-author (op=3) points to 102 in R (op=3), while 103 (op=1) points to 104 (op=1) -> 103 cycle
        j_rows = {
            101: {"vote": "1", "opinion": "3", "firstAgreement": "102", "secondAgreement": ""},
            102: {"vote": "4", "opinion": "3", "firstAgreement": "", "secondAgreement": ""},
            103: {"vote": "4", "opinion": "1", "firstAgreement": "104", "secondAgreement": ""},
            104: {"vote": "4", "opinion": "1", "firstAgreement": "103", "secondAgreement": ""},
            105: {"vote": "3", "opinion": "2", "firstAgreement": "", "secondAgreement": ""},
        }
        comps_primary = reconstruct_side_S(j_rows, [101, 102, 103, 104, 105], maj_writer=101, strict_author=False)
        # In P_primary, vote=3 (105) is in lead_set with 101, and 102 merges via symmetric op=3 -> {101,102,105} and {103,104}
        self.assertEqual(sorted(comps_primary), [[101, 102, 105], [103, 104]])

        comps_strict = reconstruct_side_S(j_rows, [101, 102, 103, 104, 105], maj_writer=101, strict_author=True)
        # In P_strict_author, 105 is separated -> {101,102}, {103,104}, {105}
        self.assertEqual(sorted(comps_strict), [[101, 102], [103, 104], [105]])

    def test_merge_silent_dissent_only_when_single_author_bloc(self) -> None:
        # One dissenting author (201) + silent dissenter (202)
        j_one = {
            201: {"vote": "2", "opinion": "2", "firstAgreement": "", "secondAgreement": ""},
            202: {"vote": "2", "opinion": "1", "firstAgreement": "", "secondAgreement": ""},
        }
        self.assertEqual(reconstruct_side_D(j_one, [201, 202], merge_silent_dissent=False), [[201], [202]])
        self.assertEqual(reconstruct_side_D(j_one, [201, 202], merge_silent_dissent=True), [[201, 202]])

        # Two separate dissenting authors (201, 203) + silent dissenter (202): must NOT merge 202
        j_two = {
            201: {"vote": "2", "opinion": "2", "firstAgreement": "", "secondAgreement": ""},
            202: {"vote": "2", "opinion": "1", "firstAgreement": "", "secondAgreement": ""},
            203: {"vote": "2", "opinion": "2", "firstAgreement": "", "secondAgreement": ""},
        }
        self.assertEqual(reconstruct_side_D(j_two, [201, 202, 203], merge_silent_dissent=True), [[201], [202], [203]])

    def test_r3_2_nonunique_key_exclusion_preserves_parallel_identity(self) -> None:
        # Nonunique-key counterexample: A=(U, P), B=(U, Q) -> citing (U, Q) MUST map uniquely to {B} with weight 1.0!
        case_rows = [
            {"caseId": "CASE_A", "usCite": "500 U.S. 100", "sctCite": "111 S. Ct. 200"},
            {"caseId": "CASE_B", "usCite": "500 U.S. 100", "sctCite": "111 S. Ct. 300"},
        ]
        idx = build_global_key_index(case_rows)
        unique_map = idx["unique_map"]
        nonunique_set = {
            (p[0], int(p[1]), int(p[2]))
            for p in (k.split(":") for k in idx["nonunique_keys"])
        }
        self.assertIn(("US", 500, 100), nonunique_set)
        self.assertNotIn(("US", 500, 100), unique_map)
        self.assertEqual(unique_map[("SCT", 111, 200)], "CASE_A")
        self.assertEqual(unique_map[("SCT", 111, 300)], "CASE_B")

        fake_op = {"cite": "900 F.3d 1", "keys_1500": {("US", 500, 100), ("SCT", 111, 300)}}
        lnk = link_opinions_to_universe([fake_op], "keys_1500", unique_map, {"CASE_A", "CASE_B"}, nonunique_set)
        self.assertEqual(lnk["lead_weights"], {"CASE_B": 1.0})
        self.assertEqual(lnk["suppressed_nonunique_key_hits"], 1)


class TestRegexAndTruncation(unittest.TestCase):
    def test_no_pinpoint_and_statute_exclusions(self) -> None:
        txt = (
            "Under Marks v. United States, 430 U.S. 188, 193 (1977), the narrowest grounds "
            "govern. Compare 547 U.S. 715, 126 S. Ct. 2208 with 547 U.S. at 740, at 553 U.S. 507, "
            "28 U.S.C. 1291, U.S.S.G. 2B1.1, and 50 U.S. App. D.C. 12."
        )
        spans = marks_match_spans(txt)
        self.assertTrue(is_marks_discussion(txt, spans))
        keys = extract_window_keys(txt, spans, 1500)
        self.assertIn(("US", 547, 715), keys)
        self.assertIn(("SCT", 126, 2208), keys)
        self.assertNotIn(("US", 430, 188), keys)  # Marks itself excluded
        self.assertNotIn(("US", 547, 740), keys)  # pinpoint excluded
        self.assertNotIn(("US", 553, 507), keys)  # 'at 553 U.S. 507' excluded

    def test_sep_header_truncation_respects_500_char_offset(self) -> None:
        early = "Smith, Circuit Judge, dissenting.\n" + ("A" * 600) + "\nJones, Circuit Judge, concurring.\nTAIL"
        trunc = truncate_lead_text(early)
        self.assertIn("Smith, Circuit Judge, dissenting.", trunc)
        self.assertNotIn("TAIL", trunc)
        self.assertNotIn("Jones, Circuit Judge, concurring.", trunc)


class TestCertifierAndLeanEquivalence(unittest.TestCase):
    def test_tier1_matches_frozen_protocol(self) -> None:
        rows = {r["id"]: r for r in evaluate_tier1()}
        self.assertEqual(len(rows), 13)
        self.assertEqual(rows["S01a"]["Sep_Votes_Marks"], {"status": "forcedAgree"})
        self.assertEqual(rows["S01b"]["FullVotes3"], {"status": "certified", "value": "deny"})
        self.assertEqual(rows["S01c"]["minRes_Votes"], [[2]])
        self.assertEqual(rows["S01c"]["Sep_Votes_Marks"]["status"], "assumptionDependent")
        self.assertEqual(rows["S02b"]["FullVotes3"], {"status": "inconsistent"})
        self.assertIsNone(rows["S02b"]["minRes_Votes"])
        self.assertEqual(rows["S03a"]["Sep_Votes_Marks"], {"status": "forcedDisagree"})
        self.assertEqual(rows["S03b"]["minRes_Votes"], [[1]])
        self.assertEqual(rows["S04a"]["FullVotes3"], {"status": "certified", "value": "tie"})
        self.assertEqual(rows["S04b"]["minRes_Votes"], [[0]])
        self.assertEqual(rows["S04b"]["minRes_Shared"], [[0]])
        self.assertEqual(rows["S05b"]["FullVotes3"], {"status": "certified", "value": "deny"})
        self.assertEqual(rows["S05b"]["minRes_Votes"], [[]])
        self.assertEqual(rows["S05b"]["minRes_Shared"], [[0]])
        self.assertEqual(rows["S05b"]["Sep_Votes_Shared"]["status"], "assumptionDependent")
        self.assertEqual(rows["S06a"]["table_verified_cert"], ["certifiedNoSubset", None])
        self.assertEqual(rows["S06a"]["Sep_Votes_Marks"], {"status": "subsetAbstains"})
        self.assertEqual(rows["S06b"]["minRes_Votes"], [[2]])

    def test_essential_reads_exhaustive_and_counterexample(self) -> None:
        """Exhaustively cross-check Theorem 9 (`essential_indices`) across lineups and verify `{00,11}` boundary."""
        from itertools import product

        lineups = valid_lineups((5, 6, 7, 8, 9))
        self.assertEqual(len(lineups), 241)

        def check_case(sw: list[int], dw: list[int], q: int, mode: str, cert: tuple[str, int | None], rho: list[str]) -> None:
            m = len(sw)
            cs = consistent_completions(m, mode, cert, rho)
            fv = lambda tau: eval_full_votes3(sw, dw, q, tau)
            pr = lambda tau: eval_plain_refusal(m, tau)
            sh = lambda tau: eval_shared_agreement(m, tau)
            ev = essential_indices(fv, rho, cs)
            ep = essential_indices(pr, rho, cs)
            es = essential_indices(sh, rho, cs)
            if not cs:
                self.assertEqual(ev, [])
                self.assertIsNone(min_resolving_subsets(fv, rho, cs))
                self.assertIsNone(inclusion_minimal_resolving_subsets(fv, rho, cs))
                self.assertIsNone(min_resolving_subsets_marks(m, mode, cert, rho))
            else:
                self.assertEqual(min_resolving_subsets(fv, rho, cs), [ev])
                self.assertEqual(inclusion_minimal_resolving_subsets(fv, rho, cs), [ev])
                self.assertEqual(min_resolving_subsets(pr, rho, cs), [ep])
                self.assertEqual(min_resolving_subsets(sh, rho, cs), [es])
                if cert[0] == "certifiedNested":
                    idx = cert[1]
                    assert idx is not None
                    em = essential_indices(lambda tau: tau[idx] if idx < len(tau) else False, rho, cs)
                    self.assertEqual(min_resolving_subsets_marks(m, mode, cert, rho), [em])
                elif cert[0] == "certifiedNoSubset":
                    self.assertEqual(min_resolving_subsets_marks(m, mode, cert, rho), [[]])
                else:
                    self.assertIsNone(min_resolving_subsets_marks(m, mode, cert, rho))

        runs = 0
        for s_t, d_t, q in lineups:
            sw, dw = list(s_t), list(d_t)
            n_blocs = len(sw) + len(dw)
            if n_blocs <= 4:
                certs: list[tuple[str, int | None]] = [("uncertified", None), ("certifiedNoSubset", None)] + [
                    ("certifiedNested", i) for i in range(len(sw))
                ]
                for mode in ("unconstrained", "monotoneFarEnd"):
                    for cert in certs:
                        for rho in product(("D", "G", "?"), repeat=n_blocs):
                            check_case(sw, dw, q, mode, cert, list(rho))
                            runs += 1
            else:
                # For 5..9-bloc lineups, check all-unknown readings in both modes
                # (plus one partial reading on 5-bloc lineups to cover all certificates)
                for mode in ("unconstrained", "monotoneFarEnd"):
                    check_case(sw, dw, q, mode, ("uncertified", None), ["?"] * n_blocs)
                    runs += 1
                    if n_blocs == 5:
                        check_case(sw, dw, q, mode, ("certifiedNested", 0), ["G", "?", "?", "D", "?"])
                        runs += 1
        self.assertEqual(runs, 54_998)

        # Verify explicit 2-row arbitrary-table counterexample `{00, 11}`, `f = fst`
        rho_ce = ["?", "?"]
        cs_ce = [[False, False], [True, True]]
        f_ce = lambda tau: tau[0]
        self.assertEqual(essential_indices(f_ce, rho_ce, cs_ce), [])
        self.assertFalse(resolves(f_ce, cs_ce, []))
        self.assertTrue(resolves(f_ce, cs_ce, [0]))
        self.assertTrue(resolves(f_ce, cs_ce, [1]))
        self.assertEqual(min_resolving_subsets(f_ce, rho_ce, cs_ce), [[0], [1]])
        self.assertEqual(inclusion_minimal_resolving_subsets(f_ce, rho_ce, cs_ce), [[0], [1]])

    def test_table_boundary_exact_cube_enumeration_and_xor_witness(self) -> None:
        """Exhaustively verify Theorem 10 over all nonempty Boolean tables for n=1,2,3 plus XOR & min-size witnesses."""
        from collections import Counter
        from itertools import combinations

        def is_isometric_cube(cube: set[int], n: int) -> bool:
            for start in cube:
                frontier = [start]
                dist = {start: 0}
                for x in frontier:
                    for j in range(n):
                        y = x ^ (1 << j)
                        if y in cube and y not in dist:
                            dist[y] = dist[x] + 1
                            frontier.append(y)
                if any(dist.get(x) != (x ^ start).bit_count() for x in cube):
                    return False
            return True

        def resolves_mask(cube: set[int], labels: dict[int, int], mask: int) -> bool:
            seen: dict[int, int] = {}
            for x in cube:
                k = x & mask
                if k in seen and seen[k] != labels[x]:
                    return False
                seen[k] = labels[x]
            return True

        total = Counter()
        discrepancies = 0
        for n in (1, 2, 3):
            for raw in range(1, 1 << (1 << n)):
                cube = {x for x in range(1 << n) if (raw >> x) & 1}
                iso = is_isometric_cube(cube, n)
                total["tables"] += 1
                total["isometric"] += int(iso)
                always_e = True
                ordered = sorted(cube)
                for bits in range(1 << len(cube)):
                    total["labelings"] += 1
                    labels = {x: (bits >> j) & 1 for j, x in enumerate(ordered)}
                    e_mask = 0
                    for x, y in combinations(ordered, 2):
                        if labels[x] != labels[y] and (x ^ y).bit_count() == 1:
                            e_mask |= x ^ y
                    good = [s for s in range(1 << n) if resolves_mask(cube, labels, s)]
                    inter = (1 << n) - 1
                    for s in good:
                        inter &= s
                    if inter != e_mask:
                        discrepancies += 1
                    mins = [s for s in good if all(t == s or (t & s) != t for t in good)]
                    if (len(mins) == 1) != (e_mask in good):
                        discrepancies += 1
                    if e_mask not in good:
                        always_e = False
                    if len(mins) > 1:
                        total["multiple_minimal"] += 1
                    total["sets"] += 1 << n
                if always_e != iso:
                    discrepancies += 1

        self.assertEqual(discrepancies, 0)
        self.assertEqual(total["tables"], 273)
        self.assertEqual(total["isometric"], 147)
        self.assertEqual(total["labelings"], 6_648)
        self.assertEqual(total["sets"], 52_816)
        self.assertEqual(total["multiple_minimal"], 632)

        # Concrete 3-coordinate witness: a = b, f(a,b,c) = a XOR c -> E = [2] (nonempty) fails to resolve
        rho3 = ["?", "?", "?"]
        c_xor = [[False, False, False], [False, False, True], [True, True, False], [True, True, True]]
        f_xor = lambda tau: tau[0] != tau[2]
        self.assertEqual(essential_indices(f_xor, rho3, c_xor), [2])
        self.assertFalse(resolves(f_xor, c_xor, [2]))
        self.assertTrue(resolves(f_xor, c_xor, [0, 2]))
        self.assertTrue(resolves(f_xor, c_xor, [1, 2]))
        self.assertEqual(min_resolving_subsets(f_xor, rho3, c_xor), [[0, 2], [1, 2]])
        self.assertEqual(inclusion_minimal_resolving_subsets(f_xor, rho3, c_xor), [[0, 2], [1, 2]])
        chk_xor = least_resolving_set_check(f_xor, rho3, c_xor)
        self.assertEqual(chk_xor["status"], "no_least")
        self.assertEqual(chk_xor["essential"], [2])
        self.assertEqual(chk_xor["inclusion_minimal"], [[0, 2], [1, 2]])
        w1, w2 = chk_xor["conflict_pair"]
        self.assertEqual(w1[2], w2[2])
        self.assertNotEqual(f_xor(w1), f_xor(w2))

        # Concrete 3-coordinate witness: unique smallest size ([0]) != least set ([[0], [1, 2]])
        c_min = [[False, False, False], [False, False, True], [False, True, False], [True, True, True]]
        f_min = lambda tau: tau[0]
        self.assertEqual(essential_indices(f_min, rho3, c_min), [])
        self.assertFalse(resolves(f_min, c_min, []))
        self.assertEqual(min_resolving_subsets(f_min, rho3, c_min), [[0]])
        self.assertEqual(inclusion_minimal_resolving_subsets(f_min, rho3, c_min), [[0], [1, 2]])
        chk_min = least_resolving_set_check(f_min, rho3, c_min)
        self.assertEqual(chk_min["status"], "no_least")
        self.assertEqual(chk_min["essential"], [])
        self.assertEqual(chk_min["inclusion_minimal"], [[0], [1, 2]])

        # Positive least-resolving check on guarded completions (S=(4,1), D=(4), q=5, rho=(?,G,?), FarEnd)
        cs_ex = consistent_completions(2, "monotoneFarEnd", ("uncertified", None), ["?", "G", "?"])
        fv_ex = lambda tau: eval_full_votes3([4, 1], [4], 5, tau)
        chk_ex = least_resolving_set_check(fv_ex, ["?", "G", "?"], cs_ex)
        self.assertEqual(chk_ex, {"status": "least", "essential": [0]})
        self.assertEqual(least_resolving_set_check(fv_ex, ["?", "?", "?"], []), {"status": "inconsistent"})

    def test_lean_python_fuzz_equivalence(self) -> None:
        """Cross-check Python certifier_eval.py directly against compiled Lean 4 PartialCertifier & EssentialReads on 30 fuzz cases."""
        import os
        import shutil

        lean_bin: Path | None = None
        env_bin = os.environ.get("LEAN_BIN")
        if env_bin and Path(env_bin).exists():
            lean_bin = Path(env_bin)
        else:
            pinned = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.35.0" / "bin" / "lean"
            if pinned.exists():
                lean_bin = pinned
            else:
                which_bin = shutil.which("lean")
                if which_bin:
                    lean_bin = Path(which_bin)
        if lean_bin is None or not lean_bin.exists():
            self.skipTest("Lean 4.35.0 not installed")

        rng = random.Random(20261224)
        cases = []
        lineup_pool = [([4, 1], [4], 5), ([3, 2, 1], [3], 5), ([4, 1], [3], 5), ([3, 3], [2], 5), ([3, 2], [2], 4)]
        val_tokens = ["G", "D", "?"]
        lean_val = {"G": "Val3.grant", "D": "Val3.deny", "?": "Val3.unknown"}

        for _ in range(30):
            sw, dw, q = rng.choice(lineup_pool)
            mode = rng.choice(["unconstrained", "monotoneFarEnd"])
            ctype = rng.choice(["certifiedNested", "certifiedNoSubset", "uncertified"])
            cert = (ctype, rng.randrange(len(sw))) if ctype == "certifiedNested" else (ctype, None)
            rho = [rng.choice(val_tokens) for _ in range(len(sw) + len(dw))]
            cases.append((sw, dw, q, mode, cert, rho))

        def lean_cert(m: int, cert: tuple[str, int | None]) -> str:
            if cert[0] == "certifiedNested":
                return f"(@" f"SubsetCert.certifiedNested {m} ⟨{cert[1]}, by decide⟩)"
            return f"(@SubsetCert.{cert[0]} {m})"

        lines = [
            "import PartialCertifier",
            "import EssentialReads",
            "open MarksIdentifiability",
            "def main : IO Unit := do",
        ]
        expected_lines = []
        for idx, (sw, dw, q, mode, cert, rho) in enumerate(cases):
            py_res = evaluate_single_case(sw, dw, q, mode, cert, rho)
            cs_py = consistent_completions(len(sw), mode, cert, rho)
            py_ess_votes = essential_indices(lambda tau: eval_full_votes3(sw, dw, q, tau), rho, cs_py)
            py_ess_plain = essential_indices(lambda tau: eval_plain_refusal(len(sw), tau), rho, cs_py)
            py_ess_shared = essential_indices(lambda tau: eval_shared_agreement(len(sw), tau), rho, cs_py)
            sw_s = "[" + ", ".join(map(str, sw)) + "]"
            dw_s = "[" + ", ".join(map(str, dw)) + "]"
            rho_s = "[" + ", ".join(lean_val[v] for v in rho) + "]"
            mode_s = f"Mode.{mode}"
            m = len(sw)
            cert_s = lean_cert(m, cert)
            lines.append(
                f'  IO.println s!"{idx}|'
                f'{{repr (certFullVotes3 {sw_s} {dw_s} {q} {mode_s} {cert_s} {rho_s})}}|'
                f'{{repr (certPlainRefusal {mode_s} {cert_s} {rho_s})}}|'
                f'{{repr (certSharedAgreement {mode_s} {cert_s} {rho_s})}}|'
                f'{{repr (certMarksSubset {mode_s} {cert_s} {rho_s})}}|'
                f'{{repr (minResolvingSubsets (evalFullVotes3 {sw_s} {dw_s} {q}) {rho_s} '
                f'(consistentCompletions {mode_s} {cert_s} {rho_s}))}}|'
                f'{{repr (inclusionMinimalResolvingSubsets (evalFullVotes3 {sw_s} {dw_s} {q}) {rho_s} '
                f'(consistentCompletions {mode_s} {cert_s} {rho_s}))}}|'
                f'{{repr (minResolvingSubsetsMarks {mode_s} {cert_s} {rho_s})}}|'
                f'{{repr (certRuleSeparation {sw_s} {dw_s} {q} {mode_s} {cert_s} {rho_s})}}|'
                f'{{repr (certVotesVsSharedSeparation {sw_s} {dw_s} {q} {mode_s} {cert_s} {rho_s})}}|'
                f'{{repr (essentialIndices (evalFullVotes3 {sw_s} {dw_s} {q}) {rho_s} '
                f'(consistentCompletions {mode_s} {cert_s} {rho_s}))}}|'
                f'{{repr (essentialIndices (evalPlainRefusal {m}) {rho_s} '
                f'(consistentCompletions {mode_s} {cert_s} {rho_s}))}}|'
                f'{{repr (essentialIndices (evalSharedAgreement {m}) {rho_s} '
                f'(consistentCompletions {mode_s} {cert_s} {rho_s}))}}"'
            )
            expected_lines.append((idx, py_res, py_ess_votes, py_ess_plain, py_ess_shared))

        with tempfile.TemporaryDirectory(prefix="marks-lean-test-") as tmp:
            lean_dir = STUDY / "lean"
            env = dict(**__import__("os").environ)
            env["LEAN_PATH"] = tmp
            for mod in ("MarksCore", "PartialCertifier", "EssentialReads"):
                r = subprocess.run(
                    [str(lean_bin), "-o", str(Path(tmp) / f"{mod}.olean"), str(lean_dir / f"{mod}.lean")],
                    cwd=lean_dir, env=env, capture_output=True, text=True, check=True,
                )
            driver = Path(tmp) / "FuzzCheck.lean"
            driver.write_text("\n".join(lines) + "\n", encoding="utf-8")
            run = subprocess.run(
                [str(lean_bin), "--run", str(driver)],
                cwd=tmp, env=env, capture_output=True, text=True, check=True,
            )
            out_lines = [ln.strip() for ln in run.stdout.splitlines() if ln.strip()]
            self.assertEqual(len(out_lines), len(cases))

            def fmt_bool_list(bs: list[bool]) -> str:
                return "[" + ", ".join("true" if b else "false" for b in bs) + "]"

            def fmt_vote(v: str) -> str:
                return f"MarksIdentifiability.VoteOut.{v}"

            def fmt_shared(v: str) -> str:
                return "MarksIdentifiability.SharedOut.open_" if v == "open" else f"MarksIdentifiability.SharedOut.{v}"

            def fmt_cert_out(d: dict, val_fmt) -> str:
                if d["status"] == "inconsistent":
                    return "MarksIdentifiability.CertOut.inconsistent"
                if d["status"] == "certified":
                    return f"MarksIdentifiability.CertOut.certified ({val_fmt(d['value'])})"
                return f"MarksIdentifiability.CertOut.ambiguous {fmt_bool_list(d['w1'])} {fmt_bool_list(d['w2'])}"

            def fmt_opt_bool(v: str) -> str:
                if v == "noSubset":
                    return "none"
                return "some true" if v == "grant" else "some false"

            def fmt_marks(d: dict) -> str:
                if d["outer"] == "unavailable":
                    return "MarksIdentifiability.MarksCertOut.unavailable"
                return f"MarksIdentifiability.MarksCertOut.eval ({fmt_cert_out(d['result'], fmt_opt_bool)})"

            def fmt_minres(mr: list[list[int]] | None) -> str:
                if mr is None:
                    return "none"
                return "some [" + ", ".join("[" + ", ".join(map(str, s)) + "]" for s in mr) + "]"

            def fmt_sep(d: dict) -> str:
                st = d["status"]
                if st == "assumptionDependent":
                    return f"MarksIdentifiability.SepOut.assumptionDependent {fmt_bool_list(d['wAgree'])} {fmt_bool_list(d['wDisagree'])}"
                return f"MarksIdentifiability.SepOut.{st}"

            def fmt_nat_list(xs: list[int]) -> str:
                return "[" + ", ".join(map(str, xs)) + "]"

            for ln, (idx, py_res, py_ev, py_ep, py_es) in zip(out_lines, expected_lines):
                parts = ln.split("|")
                self.assertEqual(int(parts[0]), idx)
                def norm(s: str) -> str:
                    return s.replace("(", "").replace(")", "").replace("  ", " ")
                self.assertEqual(norm(parts[1]), norm(fmt_cert_out(py_res["FullVotes3"], fmt_vote)))
                self.assertEqual(norm(parts[2]), norm(fmt_cert_out(py_res["PlainRefusal"], fmt_vote)))
                self.assertEqual(norm(parts[3]), norm(fmt_cert_out(py_res["SharedAgreement"], fmt_shared)))
                self.assertEqual(norm(parts[4]), norm(fmt_marks(py_res["MarksSubset"])))
                self.assertEqual(norm(parts[5]), norm(fmt_minres(py_res["minRes_Votes"])))
                self.assertEqual(norm(parts[6]), norm(fmt_minres(py_res["incMin_Votes"])))
                self.assertEqual(norm(parts[7]), norm(fmt_minres(py_res["minRes_Marks"])))
                self.assertEqual(norm(parts[8]), norm(fmt_sep(py_res["Sep_Votes_Marks"])))
                self.assertEqual(norm(parts[9]), norm(fmt_sep(py_res["Sep_Votes_Shared"])))
                self.assertEqual(norm(parts[10]), fmt_nat_list(py_ev))
                self.assertEqual(norm(parts[11]), fmt_nat_list(py_ep))
                self.assertEqual(norm(parts[12]), fmt_nat_list(py_es))
                if py_res["n_consistent"] > 0:
                    self.assertEqual(py_res["minRes_Votes"], [py_ev])
                    self.assertEqual(py_res["incMin_Votes"], [py_ev])
                    self.assertEqual(py_res["minRes_Plain"], [py_ep])
                    self.assertEqual(py_res["minRes_Shared"], [py_es])


class TestSavedStage2Results(unittest.TestCase):
    def test_saved_json_invariants_and_audits(self) -> None:
        import json

        res_dir = STUDY / "results"
        if not (res_dir / "headline_summary.json").exists():
            self.skipTest("Stage 2 results not yet generated")

        hl = json.loads((res_dir / "headline_summary.json").read_text(encoding="utf-8"))
        self.assertEqual(hl["verdicts"]["H1"], "Supported")
        self.assertEqual(hl["verdicts"]["H2"], "NotJudged")
        self.assertEqual(hl["verdicts"]["H3"], "NotJudged")
        self.assertEqual(hl["verdicts"]["H4"], "Supported")
        self.assertEqual(hl["verdicts"]["H5_scdb"], "Supported")
        self.assertEqual(hl["verdicts"]["H5_cite"], "NotJudged")
        self.assertEqual(hl["verdicts"]["H5_combined"], "NotJudged")
        self.assertEqual(hl["verdicts"]["H6"], "Inconclusive")

        t20 = json.loads((res_dir / "top20_audit.json").read_text(encoding="utf-8"))
        self.assertEqual(t20["A"], 22)
        self.assertEqual(t20["discrepancies"], 9)
        self.assertTrue(t20["stopping_rule_triggered"])
        # Exact Fraction tie-break: Barnes (501 U.S. 560) precedes Freeman (564 U.S. 522) at rank 6 vs 7
        self.assertEqual(t20["records"][5]["caseId"], "1990-117")
        self.assertEqual(t20["records"][6]["caseId"], "2010-078")

        h6a = json.loads((res_dir / "h6_audit.json").read_text(encoding="utf-8"))
        self.assertEqual(h6a["precision_audit"]["true_positives"], 10)
        self.assertEqual(h6a["precision_audit"]["n_audited"], 10)
        self.assertEqual(h6a["false_negative_audit"]["false_negatives"], 0)
        self.assertEqual(h6a["false_negative_audit"]["n_audited"], 20)

        cert = json.loads((res_dir / "certifier_eval.json").read_text(encoding="utf-8"))
        t3 = cert["tier3_segregated_batch02_diagnostic"]
        self.assertEqual(t3["archived_unconstrained_FullVotes3"], {"certified:deny": 15})
        self.assertEqual(t3["n1_unconstrained_FullVotes3"], {"ambiguous": 1, "certified": 14})
        self.assertEqual(t3["n1_unconstrained_SharedAgreement"], {"ambiguous": 3, "certified": 12})

        lean_a = json.loads((res_dir / "lean_audit.json").read_text(encoding="utf-8"))
        allowed = {"propext", "Quot.sound", "Classical.choice"}
        self.assertEqual(lean_a["lean_binary"], "lean (Lean 4.35.0)")
        self.assertEqual(len(lean_a["modules"]), 7)
        self.assertEqual(lean_a["modules"]["EssentialReads.lean"]["theorem_count"], 12)
        self.assertEqual(lean_a["modules"]["TableBoundary.lean"]["theorem_count"], 15)
        total_th = 0
        for mod_info in lean_a["modules"].values():
            total_th += mod_info["theorem_count"]
            for axs in mod_info["theorems"].values():
                self.assertTrue(set(axs).issubset(allowed))
        self.assertEqual(total_th, 89)


class TestSensitivityV2(unittest.TestCase):
    def test_theorem_2b_regression_and_counterexample(self) -> None:
        reg = check_theorem_2b_finite_regression()
        self.assertEqual(reg["lineups_checked"], 241)
        self.assertEqual(reg["total_combinations"], 41287)
        self.assertEqual(reg["unmodified_printed_failures"], 2755)
        self.assertEqual(reg["guarded_lean_matching_failures"], 0)
        ce_rows = {r["row"]: r for r in reg["counterexample"]["rows"]}
        self.assertFalse(ce_rows["GGG|D"]["binary_conflict_lhs"])
        self.assertTrue(ce_rows["GGG|D"]["unmodified_rhs"])
        self.assertFalse(ce_rows["GGG|D"]["guarded_rhs"])
        self.assertTrue(ce_rows["GGD|D"]["binary_conflict_lhs"])
        self.assertTrue(ce_rows["GGD|D"]["guarded_rhs"])

    def test_saved_sensitivity_v2_exact_replay(self) -> None:
        import json

        saved_path = STUDY / "results" / "sensitivity_v2.json"
        if not saved_path.exists():
            self.skipTest("sensitivity_v2.json not yet generated")
        recomputed = build_sensitivity_v2(STUDY)
        saved = json.loads(saved_path.read_text(encoding="utf-8"))
        self.assertEqual(recomputed, saved)

        self.assertEqual(recomputed["combinatorics_890_crosscheck"]["total_rows_verified"], 890)
        sr = recomputed["same_regime_bloc_size_sensitivity"]
        self.assertEqual(sr["prespecified_H5_cite_verdict"], "NotJudged")
        self.assertEqual(sr["prespecified_top22_discrepancies"], 9)
        self.assertEqual(sr["top22_regime_matches"], 13)
        self.assertEqual(sr["top22_exact_bloc_matches"], 11)
        self.assertAlmostEqual(sr["scenarios"]["frozen_v1"]["citation_binary"]["pct"], 28.706869, places=5)
        self.assertAlmostEqual(sr["scenarios"]["gregg_only"]["citation_binary"]["pct"], 11.964366, places=5)
        self.assertAlmostEqual(sr["scenarios"]["gardner_only"]["citation_binary"]["pct"], 28.533404, places=5)
        self.assertAlmostEqual(sr["scenarios"]["both_alternatives"]["citation_binary"]["pct"], 11.790902, places=5)

        cd = recomputed["census_drivers"]
        self.assertEqual(cd["retained_zero_binary_conflict_count"], 181)
        self.assertEqual(cd["retained_zero_tri_divergence_count"], 156)
        self.assertEqual(cd["retained_AB_count"], 153)
        self.assertEqual(cd["equal_mathematical_lineup_weight"]["count_in_C"], 143)
        self.assertEqual(cd["equal_retained_record_weight"]["count_in_C"], 60)

        t3 = recomputed["tier3_counterfactual_table"]
        self.assertTrue(t3["tier1_and_tier2_python_replay_exact"])
        self.assertEqual(len(t3["counterfactual_table"]), 4)
        self.assertEqual(t3["same_direction_sample_ids"], [10])

        bench = run_enumeration_timing_benchmark(runs=1)
        self.assertEqual([b["n_consistent"] for b in bench["benchmarks"]], [8, 512, 512])
        self.assertTrue(all(b["median_ms"] > 0 for b in bench["benchmarks"]))


if __name__ == "__main__":
    unittest.main()
