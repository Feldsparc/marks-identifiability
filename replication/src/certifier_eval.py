"""Verified Python mirror of `lean/PartialCertifier.lean` + 3-tier testbed evaluation.

Implements PROTOCOL.md §6:
- Tier 1: End-to-end table-verified synthetic witnesses S01-S06 (13 variants)
- Tier 2: Conditional pointwise doctrinal illustrations D01-D11 + majority control C01
- Tier 3: Segregated exploratory diagnostic audit of Batch 02's 60-case AI-coded labels.json
  (original vs. N1 recoding of uncertain samples 10, 14, 22 to unknown).
"""
from __future__ import annotations

from collections import Counter
import json
from pathlib import Path
from typing import Any, Callable


def all_completions(rho: list[str]) -> list[list[bool]]:
    """Exact lexicographic mirror of Lean `allCompletions` (false < true)."""
    if not rho:
        return [[]]
    head, tail = rho[0], rho[1:]
    rest = all_completions(tail)
    if head == "G":
        return [[True] + bs for bs in rest]
    if head == "D":
        return [[False] + bs for bs in rest]
    if head == "?":
        return [[False] + bs for bs in rest] + [[True] + bs for bs in rest]
    raise ValueError(f"Unknown Val3 token: {head}")


def win_all_true(m: int, tau: list[bool]) -> bool:
    return all(tau[:m])


def diss_any_true(m: int, tau: list[bool]) -> bool:
    return any(tau[m:])


def is_consistent(m: int, mode: str, cert: tuple[str, int | None], tau: list[bool]) -> bool:
    if mode == "monotoneFarEnd":
        if diss_any_true(m, tau) and not win_all_true(m, tau):
            return False
    elif mode != "unconstrained":
        raise ValueError(f"Unknown mode: {mode}")
    ctype, idx = cert
    if ctype == "certifiedNested":
        assert idx is not None and 0 <= idx < m, f"Invalid winning index {idx} for m={m}"
        val = tau[idx] if idx < len(tau) else False
        if val and not win_all_true(m, tau):
            return False
    elif ctype not in ("certifiedNoSubset", "uncertified"):
        raise ValueError(f"Unknown SubsetCert: {cert}")
    return True


def consistent_completions(
    m: int, mode: str, cert: tuple[str, int | None], rho: list[str]
) -> list[list[bool]]:
    return [tau for tau in all_completions(rho) if is_consistent(m, mode, cert, tau)]


def eval_full_votes3(sw: list[int], dw: list[int], q: int, tau: list[bool]) -> str:
    weights = sw + dw
    y = sum(w for w, b in zip(weights, tau) if b)
    n = sum(weights) - y
    if y >= q:
        return "grant"
    if n >= q:
        return "deny"
    return "tie"


def eval_plain_refusal(m: int, tau: list[bool]) -> str:
    return "grant" if win_all_true(m, tau) else "deny"


def eval_shared_agreement(m: int, tau: list[bool]) -> str:
    win = tau[:m]
    if all(win):
        return "grant"
    if all(not b for b in win):
        return "deny"
    return "open"


def cert_over_c(f: Callable[[list[bool]], Any], cs: list[list[bool]]) -> dict[str, Any]:
    if not cs:
        return {"status": "inconsistent"}
    w1 = cs[0]
    v1 = f(w1)
    for w2 in cs[1:]:
        if f(w2) != v1:
            return {"status": "ambiguous", "w1": w1, "w2": w2, "v1": v1, "v2": f(w2)}
    return {"status": "certified", "value": v1}


def cert_marks_subset(
    m: int, mode: str, cert: tuple[str, int | None], rho: list[str]
) -> dict[str, Any]:
    cs = consistent_completions(m, mode, cert, rho)
    if not cs:
        return {"outer": "eval", "result": {"status": "inconsistent"}}
    ctype, idx = cert
    if ctype == "certifiedNested":
        assert idx is not None
        res = cert_over_c(lambda tau: ("grant" if (tau[idx] if idx < len(tau) else False) else "deny"), cs)
        return {"outer": "eval", "result": res}
    if ctype == "certifiedNoSubset":
        return {"outer": "eval", "result": {"status": "certified", "value": "noSubset"}}
    if ctype == "uncertified":
        return {"outer": "unavailable"}
    raise ValueError(f"Unknown SubsetCert: {cert}")


def check_table_nested(m: int, table: list[list[bool]]) -> tuple[str, int | None]:
    for idx in range(m):
        if all((not (row[idx] if idx < len(row) else False)) or win_all_true(m, row) for row in table):
            return ("certifiedNested", idx)
    return ("certifiedNoSubset", None)


def resolves(f: Callable[[list[bool]], Any], cs: list[list[bool]], subset: list[int]) -> bool:
    seen: dict[tuple[bool, ...], Any] = {}
    for tau in cs:
        key = tuple(tau[i] if i < len(tau) else False for i in subset)
        val = f(tau)
        if key in seen and seen[key] != val:
            return False
        seen[key] = val
    return True


def power_subsets(u: list[int]) -> list[list[int]]:
    if not u:
        return [[]]
    rest = power_subsets(u[1:])
    return rest + [[u[0]] + s for s in rest]


def min_resolving_subsets(
    f: Callable[[list[bool]], Any], rho: list[str], cs: list[list[bool]]
) -> list[list[int]] | None:
    if not cs:
        return None
    u = [i for i, v in enumerate(rho) if v == "?"]
    all_res = [sub for sub in power_subsets(u) if resolves(f, cs, sub)]
    k = min(len(sub) for sub in all_res)
    return sorted([sub for sub in all_res if len(sub) == k])


def inclusion_minimal_resolving_subsets(
    f: Callable[[list[bool]], Any], rho: list[str], cs: list[list[bool]]
) -> list[list[int]] | None:
    if not cs:
        return None
    u = [i for i, v in enumerate(rho) if v == "?"]
    all_res = [sub for sub in power_subsets(u) if resolves(f, cs, sub)]
    all_sets = [set(s) for s in all_res]
    mins = [
        sub
        for sub, sset in zip(all_res, all_sets)
        if not any(len(other) < len(sset) and other.issubset(sset) for other in all_sets)
    ]
    return sorted(mins)


def min_resolving_subsets_marks(
    m: int, mode: str, cert: tuple[str, int | None], rho: list[str]
) -> list[list[int]] | None:
    cs = consistent_completions(m, mode, cert, rho)
    if not cs:
        return None
    ctype, idx = cert
    if ctype == "uncertified":
        return None
    if ctype == "certifiedNoSubset":
        return [[]]
    assert idx is not None
    return min_resolving_subsets(lambda tau: tau[idx] if idx < len(tau) else False, rho, cs)


def essential_indices(
    f: Callable[[list[bool]], Any], rho: list[str], cs: list[list[bool]]
) -> list[int]:
    """Exact Python mirror of Lean `essentialIndices` (Theorem 9, `EssentialReads.lean`).

    Returns the sorted list of unknown indices `i` for which some completion in `cs`
    has bit `i = False`, flipping bit `i` to `True` remains in `cs`, and `f` changes
    value. Under pointwise `PartialCertifier` constraints (nonempty `cs`), `[E]` is
    the unique minimum-cardinality and inclusion-minimal resolving set; on arbitrary
    filtered tables (such as `{00, 11}`), `E` need not resolve and the generic list
    routines `min_resolving_subsets` / `inclusion_minimal_resolving_subsets` apply.
    """
    if not cs:
        return []
    u = [i for i, v in enumerate(rho) if v == "?"]
    val_map = {tuple(tau): f(tau) for tau in cs}
    out: list[int] = []
    for i in u:
        for key, val in val_map.items():
            if i < len(key) and not key[i]:
                nbr = key[:i] + (True,) + key[i + 1 :]
                if nbr in val_map and val_map[nbr] != val:
                    out.append(i)
                    break
    return out


def least_resolving_set_check(
    f: Callable[[list[bool]], Any], rho: list[str], cs: list[list[bool]]
) -> dict[str, Any]:
    """General-table test for a least resolving subset (Theorem 10A, `TableBoundary.lean`).

    For any equal-length table `cs` agreeing with `rho`:
    - Returns `{"status": "inconsistent"}` when `cs` is empty.
    - Otherwise computes `E = essential_indices(f, rho, cs)` (the exact intersection of all
      resolving subsets) and groups rows by their projection onto `E`.
    - If no two rows sharing an `E`-projection disagree on `f`, `E` is the unique least
      (and unique inclusion-minimal) resolving subset (`status == "least"`).
    - Otherwise returns a concrete conflicting pair `(w1, w2)` agreeing on `E` with
      `f(w1) != f(w2)` and falls back to `inclusion_minimal_resolving_subsets` (`status == "no_least"`).
    """
    if not cs:
        return {"status": "inconsistent"}
    e = essential_indices(f, rho, cs)
    seen: dict[tuple[bool, ...], tuple[list[bool], Any]] = {}
    for tau in cs:
        key = tuple(tau[i] if i < len(tau) else False for i in e)
        val = f(tau)
        if key in seen and seen[key][1] != val:
            w1, v1 = seen[key]
            return {
                "status": "no_least",
                "essential": e,
                "conflict_pair": [w1, tau],
                "conflict_values": [v1, val],
                "inclusion_minimal": inclusion_minimal_resolving_subsets(f, rho, cs),
            }
        seen.setdefault(key, (tau, val))
    return {"status": "least", "essential": e}


def vote_matches_shared(v: str, s: str) -> bool:
    return (v == "grant" and s == "grant") or (v == "deny" and s == "deny")


def cert_rel_separation(
    agrees: Callable[[list[bool]], bool], cs: list[list[bool]]
) -> dict[str, Any]:
    if not cs:
        return {"status": "inconsistent"}
    w_a = next((tau for tau in cs if agrees(tau)), None)
    w_d = next((tau for tau in cs if not agrees(tau)), None)
    if w_a is not None and w_d is None:
        return {"status": "forcedAgree"}
    if w_a is None and w_d is not None:
        return {"status": "forcedDisagree"}
    if w_a is not None and w_d is not None:
        return {"status": "assumptionDependent", "wAgree": w_a, "wDisagree": w_d}
    return {"status": "inconsistent"}


def cert_pair_separation(
    f: Callable[[list[bool]], str], g: Callable[[list[bool]], str], cs: list[list[bool]]
) -> dict[str, Any]:
    return cert_rel_separation(lambda tau: f(tau) == g(tau), cs)


def cert_rule_separation(
    sw: list[int], dw: list[int], q: int, mode: str, cert: tuple[str, int | None], rho: list[str]
) -> dict[str, Any]:
    cs = consistent_completions(len(sw), mode, cert, rho)
    if not cs:
        return {"status": "inconsistent"}
    ctype, idx = cert
    if ctype == "certifiedNoSubset":
        return {"status": "subsetAbstains"}
    if ctype == "uncertified":
        return {"status": "subsetUncertified"}
    assert idx is not None and 0 <= idx < len(sw)
    return cert_pair_separation(
        lambda tau: eval_full_votes3(sw, dw, q, tau),
        lambda tau: "grant" if (tau[idx] if idx < len(tau) else False) else "deny",
        cs,
    )


def evaluate_single_case(
    sw: list[int], dw: list[int], q: int, mode: str, cert: tuple[str, int | None], rho: list[str]
) -> dict[str, Any]:
    m = len(sw)
    cs = consistent_completions(m, mode, cert, rho)
    fv_fn = lambda tau: eval_full_votes3(sw, dw, q, tau)
    pr_fn = lambda tau: eval_plain_refusal(m, tau)
    sh_fn = lambda tau: eval_shared_agreement(m, tau)
    return {
        "n_consistent": len(cs),
        "MarksSubset": cert_marks_subset(m, mode, cert, rho),
        "FullVotes3": cert_over_c(fv_fn, cs),
        "PlainRefusal": cert_over_c(pr_fn, cs),
        "SharedAgreement": cert_over_c(sh_fn, cs),
        "minRes_Marks": min_resolving_subsets_marks(m, mode, cert, rho),
        "minRes_Votes": min_resolving_subsets(fv_fn, rho, cs),
        "incMin_Votes": inclusion_minimal_resolving_subsets(fv_fn, rho, cs),
        "minRes_Plain": min_resolving_subsets(pr_fn, rho, cs),
        "minRes_Shared": min_resolving_subsets(sh_fn, rho, cs),
        "Sep_Votes_Marks": cert_rule_separation(sw, dw, q, mode, cert, rho),
        "Sep_Votes_Plain": cert_pair_separation(fv_fn, pr_fn, cs),
        "Sep_Votes_Shared": cert_rel_separation(lambda tau: vote_matches_shared(fv_fn(tau), sh_fn(tau)), cs),
    }


def evaluate_tier1() -> list[dict[str, Any]]:
    """Exact Tier 1 S01-S06 table-verified witnesses (PROTOCOL.md §6.1)."""
    T, F = True, False
    specs = [
        ("S01", "Audit opinions.py #1 (Regime A monotone)", [4, 1], [4], 5, [[T, T, F], [T, F, F]], [
            ("a", "monotoneFarEnd", ["G", "D", "D"]),
            ("b", "monotoneFarEnd", ["G", "D", "?"]),
            ("c", "unconstrained", ["G", "D", "?"]),
        ]),
        ("S02", "Audit opinions.py #2 (Regime A crossover dissent)", [4, 1], [4], 5, [[T, T, F], [T, F, T]], [
            ("a", "unconstrained", ["G", "D", "G"]),
            ("b", "monotoneFarEnd", ["G", "D", "G"]),
        ]),
        ("S03", "Audit opinions.py #3 (Regime C1 spare-vote)", [3, 2, 1], [3], 5, [[T, T, T, F], [T, T, F, F]], [
            ("a", "monotoneFarEnd", ["G", "G", "D", "D"]),
            ("b", "monotoneFarEnd", ["G", "?", "D", "D"]),
        ]),
        ("S04", "Regime D1 even-bench tie (8 seats)", [4, 1], [3], 5, [[T, T, F], [T, F, F]], [
            ("a", "monotoneFarEnd", ["G", "D", "D"]),
            ("b", "monotoneFarEnd", ["?", "D", "?"]),
        ]),
        ("S05", "Regime D2 even-bench tie-free (8 seats)", [3, 3], [2], 5, [[T, T, F], [T, F, F]], [
            ("a", "monotoneFarEnd", ["G", "D", "D"]),
            ("b", "monotoneFarEnd", ["?", "D", "?"]),
        ]),
        ("S06", "2D cross-cutting non-nesting (Bool x Bool)", [4, 1], [4], 5,
         [[T, T, F], [T, F, F], [F, T, F], [F, F, F]], [
            ("a", "monotoneFarEnd", ["G", "D", "?"]),
            ("b", "unconstrained", ["G", "D", "?"]),
        ]),
    ]
    out = []
    for wid, desc, sw, dw, q, table, variants in specs:
        cert = check_table_nested(len(sw), table)
        for vtag, mode, rho in variants:
            res = evaluate_single_case(sw, dw, q, mode, cert, rho)
            out.append(
                {
                    "id": f"{wid}{vtag}",
                    "witness": wid,
                    "description": desc,
                    "S": sw,
                    "D": dw,
                    "q": q,
                    "table_verified_cert": list(cert),
                    "mode": mode,
                    "rho": rho,
                    **res,
                }
            )
    return out


def evaluate_tier2() -> dict[str, Any]:
    """Exact Tier 2 D01-D11 stipulated literature illustrations + C01 majority control (PROTOCOL.md §6.2)."""
    cases = [
        ("D01", "Rapanos v. United States, 547 U.S. 715 (2006)", "Re 2019; Williams 2017",
         [4, 1], [4], 5, ("certifiedNoSubset", None), ["D", "G", "G"], ["unconstrained", "monotoneFarEnd"]),
        ("D02", "Rapanos (ambiguous dissent reading)", "Re 2019; Williams 2017",
         [4, 1], [4], 5, ("certifiedNoSubset", None), ["D", "G", "?"], ["unconstrained", "monotoneFarEnd"]),
        ("D03", "Freeman v. United States, 564 U.S. 522 (2011)", "Re 2019; Hughes 2018",
         [4, 1], [4], 5, ("uncertified", None), ["G", "D", "?"], ["unconstrained", "monotoneFarEnd"]),
        ("D04", "Fullilove v. Klutznick, 448 U.S. 448 (1980) [stylized]", "Stearns 2021 §II.B.1.a",
         [3, 2, 1], [3], 5, ("certifiedNested", 2), ["G", "G", "D", "D"], ["monotoneFarEnd", "unconstrained"]),
        ("D05", "Fullilove (uncertain intermediate bloc) [stylized]", "Stearns 2021 §II.B.1.a",
         [3, 2, 1], [3], 5, ("certifiedNested", 2), ["G", "?", "D", "D"], ["monotoneFarEnd", "unconstrained"]),
        ("D06", "United States v. Santos, 553 U.S. 507 (2008)", "Re 2019",
         [4, 1], [4], 5, ("certifiedNested", 1), ["G", "D", "D"], ["monotoneFarEnd", "unconstrained"]),
        ("D07", "Shady Grove Orthopedic, 559 U.S. 393 (2010)", "Williams 2017",
         [4, 1], [4], 5, ("uncertified", None), ["?", "D", "?"], ["monotoneFarEnd", "unconstrained"]),
        ("D08", "Apodaca v. Oregon, 406 U.S. 404 (1972)", "Re 2019",
         [4, 1], [4], 5, ("certifiedNested", 1), ["D", "G", "D"], ["monotoneFarEnd", "unconstrained"]),
        ("D09", "National Mutual v. Tidewater, 337 U.S. 582 (1949)", "Kornhauser & Sager 1993",
         [3, 2], [4], 5, ("certifiedNoSubset", None), ["G", "D", "D"], ["monotoneFarEnd", "unconstrained"]),
        ("D10", "Asahi Metal Industry, 480 U.S. 102 (1987)", "Unanimous 9-0 judgment",
         [4, 4, 1], [], 5, ("certifiedNoSubset", None), ["G", "?", "D"], ["monotoneFarEnd", "unconstrained"]),
        ("D11", "McDonald v. City of Chicago, 561 U.S. 742 (2010)", "Re 2019",
         [4, 1], [4], 5, ("certifiedNoSubset", None), ["G", "?", "D"], ["monotoneFarEnd", "unconstrained"]),
    ]
    rows = []
    for cid, name, source, sw, dw, q, cert, rho, modes in cases:
        for mode in modes:
            res = evaluate_single_case(sw, dw, q, mode, cert, rho)
            rows.append(
                {
                    "id": cid,
                    "precedent": name,
                    "source": source,
                    "S": sw,
                    "D": dw,
                    "q": q,
                    "stipulated_cert": list(cert),
                    "mode": mode,
                    "rho": rho,
                    **res,
                }
            )
    # Majority-opinion control C01
    c01_sw, c01_dw, c01_q = [5], [4], 5
    c01_valid_fractured = (
        c01_q > 0
        and sum(c01_sw) >= c01_q
        and all(0 < w < c01_q for w in c01_sw)
        and all(w > 0 for w in c01_dw)
    )
    assert not c01_valid_fractured
    return {
        "note": "SubsetCert flags in Tier 2 are stipulated doctrinal-literature assumptions; evaluations test conditional pointwise certification.",
        "illustrations": rows,
        "control_C01": {
            "id": "C01",
            "precedent": "Marks v. United States, 430 U.S. 188 (1977)",
            "S": c01_sw,
            "D": c01_dw,
            "q": c01_q,
            "valid_fractured": c01_valid_fractured,
            "rejection_reason": "max(S) = 5 >= q = 5 (majority opinion, not fractured)",
        },
    }


def evaluate_tier3_batch02_diagnostic(
    labels_path: Path,
    v_primary_by_us_key: dict[tuple[str, int, int], dict[str, Any]] | None = None,
) -> dict[str, Any]:
    """Strictly segregated, FAITHFUL retrospective diagnostic audit of Batch 02's archived 60-case labels.json.

    Uses the exact archived `blocs[].justices`, `blocs[].supported_judgment`, `blocs[].with_court`,
    and `direction` from labels.json:
    - Original archived readings (both Unconstrained and MonotoneFarEnd);
    - Exact Audit N1 uncertainty recoding of samples 10 (Scalia plurality -> ?),
      14 (Thomas concurrence -> ?), and 22 (Brennan plurality -> ?);
    - Separately labeled counterfactual sensitivity masking dissent readings ('?') to
      illustrate how MonotoneFarEnd substitutes for unobserved dissent readings.
    """
    import re as _re

    data = json.loads(labels_path.read_text(encoding="utf-8"))
    rows = data["labels"] if isinstance(data, dict) and "labels" in data else data
    us_re = _re.compile(r"\b(\d{1,3})\s+U\.?\s*S\.?\s+(\d{1,4})\b")

    # Audit N1 uncertain bloc index within ordered winning+dissenting blocs for samples 10, 14, 22
    # - n=10 (Rapanos): Scalia plurality (index 0, "arguably harmless")
    # - n=14 (Randall v. Sorrell): Thomas concurrence (index 2, "Vermont limits, not Montana's")
    # - n=22 (Soto-Lopez): Brennan plurality (index 0, "different standard of scrutiny leaves result uncertain")
    n1_uncertain_bloc_idx = {10: 0, 14: 2, 22: 0}

    use_counts = Counter(r.get("use", "missing") for r in rows)
    supporters_counts = Counter(r.get("supporters", "none") for r in rows if r.get("use") == "applies")

    def map_with_court(with_court: Any, direction: str) -> str:
        if with_court is None:
            return "?"
        if direction == "same":
            return "G" if with_court else "D"
        if direction == "opposite":
            return "D" if with_court else "G"
        raise ValueError(f"Unexpected direction: {direction}")

    split_audits = []
    orig_unc_votes = Counter()
    orig_far_votes = Counter()
    orig_unc_sep_plain = Counter()
    n1_unc_votes = Counter()
    n1_unc_plain = Counter()
    n1_unc_shared = Counter()
    cf_dissent_unc_votes = Counter()
    cf_dissent_far_votes = Counter()

    for row in rows:
        if row.get("use") != "applies":
            continue
        sup = str(row.get("supporters", ""))
        if "split" not in sup:
            continue
        n_idx = int(row["n"])
        direction = str(row["direction"])
        decision = str(row.get("decision", ""))
        blocs = row["blocs"]
        win_blocs = [b for b in blocs if b["supported_judgment"]]
        diss_blocs = [b for b in blocs if not b["supported_judgment"]]
        sw = [int(b["justices"]) for b in win_blocs]
        dw = [int(b["justices"]) for b in diss_blocs]
        q = (sum(sw) + sum(dw)) // 2 + 1

        rho_orig = [map_with_court(b["with_court"], direction) for b in win_blocs] + [
            map_with_court(b["with_court"], direction) for b in diss_blocs
        ]
        rho_n1 = list(rho_orig)
        if n_idx in n1_uncertain_bloc_idx:
            rho_n1[n1_uncertain_bloc_idx[n_idx]] = "?"

        # Separate counterfactual: mask dissenters to '?' on archived weights
        rho_cf_no_dissent = rho_orig[: len(sw)] + ["?"] * len(dw)

        cert_unc: tuple[str, int | None] = ("uncertified", None)
        res_orig_unc = evaluate_single_case(sw, dw, q, "unconstrained", cert_unc, rho_orig)
        res_orig_far = evaluate_single_case(sw, dw, q, "monotoneFarEnd", cert_unc, rho_orig)
        res_n1_unc = evaluate_single_case(sw, dw, q, "unconstrained", cert_unc, rho_n1)
        res_n1_far = evaluate_single_case(sw, dw, q, "monotoneFarEnd", cert_unc, rho_n1)
        res_cf_unc = evaluate_single_case(sw, dw, q, "unconstrained", cert_unc, rho_cf_no_dissent)
        res_cf_far = evaluate_single_case(sw, dw, q, "monotoneFarEnd", cert_unc, rho_cf_no_dissent)

        orig_unc_votes[f"{res_orig_unc['FullVotes3']['status']}:{res_orig_unc['FullVotes3'].get('value', '')}"] += 1
        orig_far_votes[f"{res_orig_far['FullVotes3']['status']}:{res_orig_far['FullVotes3'].get('value', '')}"] += 1
        orig_unc_sep_plain[res_orig_unc["Sep_Votes_Plain"]["status"]] += 1
        n1_unc_votes[res_n1_unc["FullVotes3"]["status"]] += 1
        n1_unc_plain[res_n1_unc["PlainRefusal"]["status"]] += 1
        n1_unc_shared[res_n1_unc["SharedAgreement"]["status"]] += 1
        cf_dissent_unc_votes[res_cf_unc["FullVotes3"]["status"]] += 1
        cf_dissent_far_votes[res_cf_far["FullVotes3"]["status"]] += 1

        m_us = us_re.search(decision)
        us_key = ("US", int(m_us.group(1)), int(m_us.group(2))) if m_us else None
        scdb_rec = v_primary_by_us_key.get(us_key) if (v_primary_by_us_key and us_key) else None

        split_audits.append(
            {
                "n": n_idx,
                "cite": row.get("cite", ""),
                "decision": decision,
                "supporters": sup,
                "direction": direction,
                "n1_flagged": n_idx in n1_uncertain_bloc_idx,
                "in_V_primary": scdb_rec is not None,
                "scdb_sub_regime": str(scdb_rec["sub_regime"]) if scdb_rec else "NOT_IN_V_PRIMARY",
                "archived_S": sw,
                "archived_D": dw,
                "q": q,
                "rho_archived": rho_orig,
                "rho_n1": rho_n1,
                "archived_unconstrained_FullVotes3": res_orig_unc["FullVotes3"],
                "archived_unconstrained_PlainRefusal": res_orig_unc["PlainRefusal"],
                "archived_unconstrained_SharedAgreement": res_orig_unc["SharedAgreement"],
                "archived_unconstrained_minRes_Votes": res_orig_unc["minRes_Votes"],
                "archived_unconstrained_Sep_Votes_Plain": res_orig_unc["Sep_Votes_Plain"],
                "archived_far_FullVotes3": res_orig_far["FullVotes3"],
                "n1_unconstrained_FullVotes3": res_n1_unc["FullVotes3"],
                "n1_unconstrained_PlainRefusal": res_n1_unc["PlainRefusal"],
                "n1_unconstrained_SharedAgreement": res_n1_unc["SharedAgreement"],
                "n1_unconstrained_minRes_Votes": res_n1_unc["minRes_Votes"],
                "n1_unconstrained_minRes_Shared": res_n1_unc["minRes_Shared"],
                "n1_far_FullVotes3": res_n1_far["FullVotes3"],
                "counterfactual_no_dissent_unc_Votes": res_cf_unc["FullVotes3"]["status"],
                "counterfactual_no_dissent_far_Votes": res_cf_far["FullVotes3"]["status"],
            }
        )

    return {
        "segregation_notice": "EXPLORATORY DIAGNOSTIC AUDIT ONLY (AI-coded Batch 02 archive; never combined with confirmatory H1-H6).",
        "total_cases": len(rows),
        "use_counts": dict(use_counts),
        "applies_supporters_counts": dict(supporters_counts),
        "n_splits": len(split_audits),
        "n_splits_in_V_primary": sum(1 for r in split_audits if r["in_V_primary"]),
        "archived_unconstrained_FullVotes3": dict(orig_unc_votes),
        "archived_monotoneFarEnd_FullVotes3": dict(orig_far_votes),
        "archived_unconstrained_Sep_Votes_Plain": dict(orig_unc_sep_plain),
        "n1_unconstrained_FullVotes3": dict(n1_unc_votes),
        "n1_unconstrained_PlainRefusal": dict(n1_unc_plain),
        "n1_unconstrained_SharedAgreement": dict(n1_unc_shared),
        "counterfactual_dissent_unobserved_unconstrained_FullVotes3": dict(cf_dissent_unc_votes),
        "counterfactual_dissent_unobserved_monotoneFarEnd_FullVotes3": dict(cf_dissent_far_votes),
        "splits": split_audits,
    }
