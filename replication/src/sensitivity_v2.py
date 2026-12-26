#!/usr/bin/env python3
"""Deterministic v2 sensitivity, independent recount, and finite regression module.

Pure Python standard library only (Python 3.9+). Reproduces from committed
`results/` and `src/` artifacts:
  1. Theorem 2(b) finite regression across all 241 valid N in {5..9} lineups
     (41,287 lineup/row/nested-index combinations: 2,755 failures when the
     refusal guard k.r(x) = false is omitted vs. 0 failures for the guarded
     Lean-matching statement).
  2. Independent union-mask dynamic-programming recount of all 890 rows across
     all 5 combinatorial universes in `results/combinatorics.json`.
  3. Post-hoc same-regime bloc-size sensitivities for Gregg v. Georgia and
     Gardner v. Florida holding primary CAP W_1500 weights fixed (preserving
     prespecified H5_cite = NotJudged and top-22 discrepancy count 9/22).
  4. Census driver decomposition (241 mathematical lineups vs. 241 retained SCDB
     records across 75 distinct lineups; 181/241 zero binary conflict, 156/241
     zero 3-way divergence, share in C and conditional mean in C).
  5. Segregated exploratory Tier 3 four-row counterfactual summary table
     (verified by direct complete-vector enumeration alongside `certifier_eval.py`).
  6. Representative full `evaluate_single_case` enumeration complexity checks
     (and optional local wall-clock timing benchmark via `--benchmark`).

Usage:
  python3 -B studies/marks-identifiability/src/sensitivity_v2.py
  python3 -B studies/marks-identifiability/src/sensitivity_v2.py --verify
  python3 -B studies/marks-identifiability/src/sensitivity_v2.py --benchmark
"""

from __future__ import annotations

import argparse
from collections import Counter
import csv
from fractions import Fraction
from itertools import combinations_with_replacement, product
import json
import math
from pathlib import Path
import platform
import statistics
import sys
import time
from typing import Any

SRC_DIR = Path(__file__).resolve().parent
STUDY_DIR = SRC_DIR.parent
RESULTS_DIR = STUDY_DIR / "results"

if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))


def frac_dict(f: Fraction) -> dict[str, Any]:
    return {
        "num": f.numerator,
        "den": f.denominator,
        "float": float(f),
        "pct": round(100.0 * float(f), 6),
    }


def _partitions(n: int) -> list[tuple[int, ...]]:
    if n == 0:
        return [()]
    out: list[tuple[int, ...]] = []
    for k in range(1, n + 1):
        for comb in combinations_with_replacement(range(1, n - k + 2), k):
            if sum(comb) == n:
                out.append(tuple(reversed(comb)))
    return out


def _all_valid_lineups_5_9() -> list[tuple[tuple[int, ...], tuple[int, ...]]]:
    keys: set[tuple[tuple[int, ...], tuple[int, ...]]] = set()
    for n in range(5, 10):
        q = n // 2 + 1
        for w in range(q, n + 1):
            for s in _partitions(w):
                if max(s) <= n // 2:
                    for d in _partitions(n - w):
                        keys.add((s, d))
    return sorted(keys, key=lambda kv: (sum(kv[0]) + sum(kv[1]), kv[0], kv[1]))


def _classify_subregime_independent(s: tuple[int, ...], d: tuple[int, ...]) -> str:
    w = sum(s)
    n = w + sum(d)
    q = n // 2 + 1
    if not (len(s) > 1 and max(s) < q <= w):
        raise ValueError(f"Invalid fractured lineup: S={s}, D={d}")
    if w - min(s) >= q:
        return "C1" if d else "C2"
    if n % 2 == 1:
        return "A" if len(d) == 1 else "B"
    sums = {0}
    for v in s:
        sums |= {x + v for x in sums}
    return "D1" if (q - 1) in sums else "D2"


def _count_union_mask(
    s: tuple[int, ...],
    d: tuple[int, ...],
    require_far: bool,
    include_singleton_v0: bool,
) -> tuple[int, int, int, int]:
    """Independent union-mask subset-sum DP counter (imports no study combinatorics code)."""
    m = len(s)
    n = sum(s) + sum(d)
    q = n // 2 + 1
    hist = [[0] * (1 << m) for _ in range(3)]
    for v in product((0, 1), repeat=m + len(d)):
        all_win = all(v[:m])
        any_dis = any(v[m:])
        if all_win and not any_dis:
            continue  # required original row v0
        if require_far and (not all_win) and any_dis:
            continue
        yes_tot = sum(a * b for a, b in zip(s + d, v))
        mask = 0 if all_win else sum(v[i] << i for i in range(m))
        hist[0][mask] += 1
        if mask == 0 and not all_win:
            if not (yes_tot < q and n - yes_tot >= q):
                raise RuntimeError(f"Unexpected unanimous refusal quorum for S={s}, D={d}")
        if all_win or yes_tot < q:
            hist[1][mask] += 1
        if all_win or (n - yes_tot >= q):
            hist[2][mask] += 1

    def tally(h: list[int]) -> tuple[int, int]:
        arr = list(h)
        for i in range(m):
            bit = 1 << i
            for j in range(1 << m):
                if j & bit:
                    arr[j] += arr[j ^ bit]
        ways = [(1 << k) - (0 if include_singleton_v0 else 1) for k in arr]
        total = ways[-1]
        for i in range(m):
            bit = 1 << i
            for j in range(1 << m):
                if j & bit:
                    ways[j] -= ways[j ^ bit]
        return total, total - ways[-1]

    space, defined = tally(hist[0])
    no_bin = tally(hist[1])[1]
    no_tri = tally(hist[2])[1]
    return space, defined, defined - no_bin, defined - no_tri


def check_theorem_2b_finite_regression() -> dict[str, Any]:
    """Finite regression over all 241 valid N in {5..9} lineups, all rows, and all nested indices."""
    lineups = _all_valid_lineups_5_9()
    if len(lineups) != 241:
        raise RuntimeError(f"Expected 241 lineups, got {len(lineups)}")

    total_combos = 0
    unmodified_failures = 0
    guarded_failures = 0

    for s, d in lineups:
        w = sum(s)
        n = w + sum(d)
        q = n // 2 + 1
        m = len(s)
        for row in product((0, 1), repeat=m + len(d)):
            ys = sum(x * b for x, b in zip(s, row[:m]))
            yd = sum(x * b for x, b in zip(d, row[m:]))
            for k in range(m):
                # On two-row domain {v0, row}, k is nested iff row[k] == 1 implies all winners grant (ys == w).
                if row[k] and ys < w:
                    continue
                total_combos += 1
                lhs = (row[k] == 0) and (ys + yd >= q)
                rhs_unmodified = (ys >= q) or (ys < q and yd > 0 and ys + yd >= q)
                rhs_guarded = (row[k] == 0) and rhs_unmodified
                if lhs != rhs_unmodified:
                    unmodified_failures += 1
                if lhs != rhs_guarded:
                    guarded_failures += 1

    if total_combos != 41287 or unmodified_failures != 2755 or guarded_failures != 0:
        raise RuntimeError(
            f"Unexpected Theorem 2(b) counts: combos={total_combos}, "
            f"unmodified_failures={unmodified_failures}, guarded_failures={guarded_failures}"
        )

    # Explicit concrete counterexample: S=(3,2,1), D=(3), q=5, k=index 2 (1-seat bloc)
    # Domain rows: GGG|D (1,1,1,0) and GGD|D (1,1,0,0).
    s_ce, d_ce, q_ce, k_ce = (3, 2, 1), (3,), 5, 2
    ce_rows = []
    for label, row in (("GGG|D", (1, 1, 1, 0)), ("GGD|D", (1, 1, 0, 0))):
        ys = sum(x * b for x, b in zip(s_ce, row[:3]))
        yd = sum(x * b for x, b in zip(d_ce, row[3:]))
        lhs = (row[k_ce] == 0) and (ys + yd >= q_ce)
        rhs_unmod = (ys >= q_ce) or (ys < q_ce and yd > 0 and ys + yd >= q_ce)
        rhs_guard = (row[k_ce] == 0) and rhs_unmod
        ce_rows.append(
            {
                "row": label,
                "k_grants": bool(row[k_ce]),
                "yes_S": ys,
                "yes_D": yd,
                "binary_conflict_lhs": lhs,
                "unmodified_rhs": rhs_unmod,
                "guarded_rhs": rhs_guard,
            }
        )

    return {
        "scope": "Finite regression over two-row domains {v0, row} across all 241 valid N in {5..9} lineups; general proof resides in lean/MarksCore.lean (subset_conflict_decomp).",
        "lineups_checked": len(lineups),
        "total_combinations": total_combos,
        "unmodified_printed_failures": unmodified_failures,
        "guarded_lean_matching_failures": guarded_failures,
        "counterexample": {
            "S": list(s_ce),
            "D": list(d_ce),
            "q": q_ce,
            "nested_index": k_ce,
            "rows": ce_rows,
        },
    }


def verify_all_890_combinatorics_rows(
    results_dir: Path,
) -> tuple[dict[str, Any], dict[tuple[tuple[int, ...], tuple[int, ...]], tuple[Fraction, Fraction]]]:
    """Independently cross-check all 890 rows across all 5 universes in results/combinatorics.json."""
    all_keys = set(_all_valid_lineups_5_9())
    comb_data = json.loads((results_dir / "combinatorics.json").read_text(encoding="utf-8"))
    rates_by_univ: dict[tuple[str, tuple[int, ...], tuple[int, ...]], tuple[Fraction, Fraction]] = {}
    universe_counts: dict[str, int] = {}
    total_rows = 0

    for name in sorted(comb_data):
        tab = comb_data[name]
        rows = tab["rows"]
        keys = {(tuple(z["S"]), tuple(z["D"])) for z in rows}
        expected = {
            k
            for k in all_keys
            if (
                name.startswith("U_all")
                or (name.startswith("U_9_") and sum(k[0]) + sum(k[1]) == 9)
                or (
                    name.startswith("U_55")
                    and sum(k[0]) + sum(k[1]) >= 8
                    and len(k[0]) + len(k[1]) in (3, 4)
                )
            )
        }
        if keys != expected or len(rows) != len(keys):
            raise RuntimeError(f"Universe key mismatch for {name}: got {len(rows)}, expected {len(expected)}")
        for z in rows:
            s = tuple(int(x) for x in z["S"])
            d = tuple(int(x) for x in z["D"])
            if _classify_subregime_independent(s, d) != z["sub_regime"]:
                raise RuntimeError(f"Sub-regime mismatch on {name} {s}|{d}")
            got_counts = _count_union_mask(s, d, bool(tab["require_far"]), bool(tab["include_singleton_v0"]))
            exp_counts = tuple(
                int(z[k])
                for k in ("total_spaces", "subset_defined", "binary_conflicts", "tri_divergences")
            )
            if got_counts != exp_counts:
                raise RuntimeError(f"Count mismatch on {name} {s}|{d}: {got_counts} != {exp_counts}")
            rates_by_univ[(name, s, d)] = (
                Fraction(got_counts[2], got_counts[1]),
                Fraction(got_counts[3], got_counts[1]),
            )
            total_rows += 1
        universe_counts[name] = len(keys)

    if total_rows != 890:
        raise RuntimeError(f"Expected 890 combinatorial rows across 5 universes, got {total_rows}")

    primary_rates = {k: rates_by_univ[("U_all_5_9_far_v0", k[0], k[1])] for k in all_keys}
    summary = {
        "total_rows_verified": total_rows,
        "universes": universe_counts,
        "method": "Independent union-mask subset-sum dynamic programming (zero imports from src/combinatorics.py).",
    }
    return summary, primary_rates


def _parse_dash_vec(text: str) -> tuple[int, ...]:
    return tuple(int(x) for x in text.split("-") if x and x != "0")


def compute_same_regime_bloc_sensitivities_and_drivers(
    results_dir: Path,
    primary_rates: dict[tuple[tuple[int, ...], tuple[int, ...]], tuple[Fraction, Fraction]],
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Compute exact same-regime Gregg/Gardner bloc-size sensitivities and census drivers."""
    with (results_dir / "v_primary_census.csv").open("r", encoding="utf-8", newline="") as f:
        cases = list(csv.DictReader(f))
    if len(cases) != 241 or len({c["caseId"] for c in cases}) != 241:
        raise RuntimeError(f"Expected 241 unique caseIds in v_primary_census.csv, got {len(cases)}")

    lineups: dict[str, tuple[tuple[int, ...], tuple[int, ...]]] = {}
    cap_weights: dict[str, Fraction] = {}
    for c in cases:
        cid = c["caseId"]
        sd = (_parse_dash_vec(c["S"]), _parse_dash_vec(c["D"]))
        if _classify_subregime_independent(*sd) != c["sub_regime"]:
            raise RuntimeError(f"Sub-regime mismatch in v_primary_census.csv for {cid}")
        lineups[cid] = sd
        cap_weights[cid] = Fraction(c["cap_w1500_weight"]).limit_denominator(100)

    if sum(cap_weights.values(), Fraction(0)) != Fraction(188, 1):
        raise RuntimeError(f"Recovered CAP weights sum to {sum(cap_weights.values())}, expected 188")
    if sum(1 for v in cap_weights.values() if v > 0) != 55:
        raise RuntimeError("Expected exactly 55 positive CAP weights")

    app = json.loads((results_dir / "appellate_h2_h3_h5_h6.json").read_text(encoding="utf-8"))
    top20 = json.loads((results_dir / "top20_audit.json").read_text(encoding="utf-8"))
    headers = json.loads((results_dir / "top20_headers_raw.json").read_text(encoding="utf-8"))["entries"]

    for entry in headers:
        cid = entry["caseId"]
        if Fraction(entry["primary_cap_weight_exact"]) != cap_weights[cid]:
            raise RuntimeError(f"Exact CAP weight mismatch on top-22 case {cid}")

    def eval_four(mapping: dict[str, tuple[tuple[int, ...], tuple[int, ...]]]) -> dict[str, dict[str, Any]]:
        n_c = Fraction(len(mapping), 1)
        tot_w = sum(cap_weights.values(), Fraction(0))
        census_bin = sum((primary_rates[v][0] for v in mapping.values()), Fraction(0)) / n_c
        census_tri = sum((primary_rates[v][1] for v in mapping.values()), Fraction(0)) / n_c
        cite_bin = sum((cap_weights[k] * primary_rates[v][0] for k, v in mapping.items()), Fraction(0)) / tot_w
        cite_tri = sum((cap_weights[k] * primary_rates[v][1] for k, v in mapping.items()), Fraction(0)) / tot_w
        return {
            "census_binary": frac_dict(census_bin),
            "census_tri": frac_dict(census_tri),
            "citation_binary": frac_dict(cite_bin),
            "citation_tri": frac_dict(cite_tri),
        }

    # Verify frozen v1 matches saved exact Fractions in appellate_h2_h3_h5_h6.json
    h5 = app["H5_exact"]
    base_eval = eval_four(lineups)
    for key, grp, attr in (
        ("census_binary", "scdb_weighted", "mean_binary"),
        ("census_tri", "scdb_weighted", "mean_tri"),
        ("citation_binary", "cite_weighted", "mean_binary"),
        ("citation_tri", "cite_weighted", "mean_tri"),
    ):
        got_f = Fraction(base_eval[key]["num"], base_eval[key]["den"])
        exp_f = Fraction(h5[grp][attr]["num"], h5[grp][attr]["den"])
        if got_f != exp_f:
            raise RuntimeError(f"Baseline H5 exact Fraction mismatch on {key}: {got_f} != {exp_f}")

    # Identify same-regime MATCH cases whose official bloc sizes differ from P_primary
    records = top20["records"]
    regime_matches = [r for r in records if r["audit_status"] == "MATCH"]
    same_regime_diff_blocs = [
        r
        for r in regime_matches
        if r["official_S"] != r["P_primary_S"] or r["official_D"] != r["P_primary_D"]
    ]
    exact_bloc_matches = len(regime_matches) - len(same_regime_diff_blocs)
    if len(regime_matches) != 13 or exact_bloc_matches != 11 or len(same_regime_diff_blocs) != 2:
        raise RuntimeError(
            f"Expected 13 regime matches (11 exact bloc, 2 same-regime diff), got "
            f"{len(regime_matches)}/{exact_bloc_matches}/{len(same_regime_diff_blocs)}"
        )

    alt_cases: list[dict[str, Any]] = []
    delta_map: dict[str, tuple[tuple[int, ...], tuple[int, ...]]] = {}
    by_case_name: dict[str, dict[str, Any]] = {}
    frozen_cap_bin_num = sum(
        (cap_weights[k] * primary_rates[v][0] for k, v in lineups.items()), Fraction(0)
    )

    for r in same_regime_diff_blocs:
        cid = r["caseId"]
        old_sd = lineups[cid]
        new_sd = (tuple(int(x) for x in r["official_S"]), tuple(int(x) for x in r["official_D"]))
        if _classify_subregime_independent(*old_sd) != _classify_subregime_independent(*new_sd):
            raise RuntimeError(f"Expected same sub-regime on {cid}")
        delta_map[cid] = new_sd
        w_f = cap_weights[cid]
        old_bin = primary_rates[old_sd][0]
        new_bin = primary_rates[new_sd][0]
        cap_contrib_share = (w_f * old_bin) / frozen_cap_bin_num
        case_info = {
            "rank": int(r["rank"]),
            "caseId": cid,
            "usCite": r["usCite"],
            "caseName": r["caseName"],
            "sub_regime": r["P_primary_sub_regime"],
            "P_primary_S": list(old_sd[0]),
            "P_primary_D": list(old_sd[1]),
            "official_S": list(new_sd[0]),
            "official_D": list(new_sd[1]),
            "cap_w1500_weight": frac_dict(w_f),
            "cap_w1500_weight_share": frac_dict(w_f / Fraction(188, 1)),
            "old_binary_rate": frac_dict(old_bin),
            "new_binary_rate": frac_dict(new_bin),
            "share_of_frozen_cap_binary_numerator": frac_dict(cap_contrib_share),
        }
        alt_cases.append(case_info)
        by_case_name[r["caseName"]] = case_info

    gregg_cid = by_case_name["Gregg v. Georgia"]["caseId"]
    gardner_cid = by_case_name["Gardner v. Florida"]["caseId"]

    scenarios = {
        "frozen_v1": base_eval,
        "gregg_only": eval_four({**lineups, gregg_cid: delta_map[gregg_cid]}),
        "gardner_only": eval_four({**lineups, gardner_cid: delta_map[gardner_cid]}),
        "both_alternatives": eval_four({**lineups, **delta_map}),
    }

    unw_bin = Fraction(h5["unweighted_mean_binary"]["num"], h5["unweighted_mean_binary"]["den"])
    unw_tri = sum((v[1] for v in primary_rates.values()), Fraction(0)) / Fraction(len(primary_rates), 1)
    half_bar = unw_bin / 2

    same_regime_sens = {
        "status": "post_hoc_exploratory_sensitivity",
        "prespecified_H5_cite_verdict": h5["H5_cite_verdict"],
        "prespecified_top22_A": int(top20["A"]),
        "prespecified_top22_discrepancies": int(top20["discrepancies"]),
        "top22_regime_matches": len(regime_matches),
        "top22_exact_bloc_matches": exact_bloc_matches,
        "top22_same_regime_bloc_differences": len(same_regime_diff_blocs),
        "fixed_cap_total_weight": 188,
        "descriptive_half_threshold_binary": frac_dict(half_bar),
        "cases": alt_cases,
        "scenarios": scenarios,
    }

    # Census drivers decomposition
    all_keys_list = sorted(primary_rates.keys())
    math_c_rates = [primary_rates[k][0] for k in all_keys_list if _classify_subregime_independent(*k)[0] == "C"]
    scdb_c_rates = [primary_rates[v][0] for v in lineups.values() if _classify_subregime_independent(*v)[0] == "C"]
    if not all((primary_rates[k][0] > 0) == (_classify_subregime_independent(*k)[0] == "C") for k in all_keys_list):
        raise RuntimeError("Positive binary conflict under FarEnd must coincide exactly with Regime C")

    math_share_c = Fraction(len(math_c_rates), len(all_keys_list))
    math_mean_given_c = sum(math_c_rates, Fraction(0)) / Fraction(len(math_c_rates), 1)
    scdb_share_c = Fraction(len(scdb_c_rates), len(lineups))
    scdb_mean_given_c = sum(scdb_c_rates, Fraction(0)) / Fraction(len(scdb_c_rates), 1)

    if math_share_c * math_mean_given_c != unw_bin:
        raise RuntimeError("Mathematical C decomposition identity failed")
    scdb_bin = Fraction(base_eval["census_binary"]["num"], base_eval["census_binary"]["den"])
    if scdb_share_c * scdb_mean_given_c != scdb_bin:
        raise RuntimeError("SCDB C decomposition identity failed")

    subreg_counts = Counter(_classify_subregime_independent(*v) for v in lineups.values())
    zero_bin = sum(1 for v in lineups.values() if primary_rates[v][0] == 0)
    zero_tri = sum(1 for v in lineups.values() if primary_rates[v][1] == 0)
    top8 = Counter(lineups.values()).most_common(8)
    top8_count = sum(n for _, n in top8)
    if zero_bin != 181 or zero_tri != 156 or top8_count != 115 or not all(primary_rates[k][0] == 0 for k, _ in top8):
        raise RuntimeError(f"Unexpected census zero-conflict counts: {zero_bin}, {zero_tri}, {top8_count}")

    census_drivers = {
        "n_mathematical_lineups": len(all_keys_list),
        "n_retained_records": len(lineups),
        "n_distinct_observed_lineups": len(set(lineups.values())),
        "retained_zero_binary_conflict_count": zero_bin,
        "retained_zero_tri_divergence_count": zero_tri,
        "retained_AB_count": subreg_counts["A"] + subreg_counts["B"],
        "retained_ABD2_count": subreg_counts["A"] + subreg_counts["B"] + subreg_counts["D2"],
        "retained_top8_lineups_count": top8_count,
        "retained_top8_all_zero_binary": True,
        "equal_mathematical_lineup_weight": {
            "count_in_C": len(math_c_rates),
            "total": len(all_keys_list),
            "share_in_C": frac_dict(math_share_c),
            "mean_binary_given_C": frac_dict(math_mean_given_c),
            "overall_binary": frac_dict(unw_bin),
            "overall_tri": frac_dict(unw_tri),
        },
        "equal_retained_record_weight": {
            "count_in_C": len(scdb_c_rates),
            "total": len(lineups),
            "share_in_C": frac_dict(scdb_share_c),
            "mean_binary_given_C": frac_dict(scdb_mean_given_c),
            "overall_binary": base_eval["census_binary"],
            "overall_tri": base_eval["census_tri"],
        },
        "relative_reduction_binary_pct": round(100.0 * float(1 - scdb_bin / unw_bin), 6),
        "relative_reduction_tri_pct": round(
            100.0 * float(1 - Fraction(base_eval["census_tri"]["num"], base_eval["census_tri"]["den"]) / unw_tri), 6
        ),
    }
    return same_regime_sens, census_drivers


def _direct_full_votes3(s: list[int], d: list[int], q: int, rho: list[str], far: bool) -> str:
    """Independent direct vote completion check without importing certifier_eval."""
    vals: set[str] = set()
    m = len(s)
    weights = s + d
    n_tot = sum(weights)
    choices = [([0, 1] if a == "?" else [1 if a == "G" else 0]) for a in rho]
    for bits in product(*choices):
        if far and any(bits[m:]) and not all(bits[:m]):
            continue
        yes = sum(w * b for w, b in zip(weights, bits))
        if yes >= q:
            vals.add("grant")
        elif n_tot - yes >= q:
            vals.add("deny")
        else:
            vals.add("tie")
    if not vals:
        return "inconsistent"
    return next(iter(vals)) if len(vals) == 1 else "ambiguous"


def compute_tier3_counterfactual_table(results_dir: Path) -> dict[str, Any]:
    """Verify Tier 1/2 replay and build the exact 4-row Tier 3 counterfactual summary table."""
    import certifier_eval as ce

    saved = json.loads((results_dir / "certifier_eval.json").read_text(encoding="utf-8"))
    if ce.evaluate_tier1() != saved["tier1_synthetic_S01_S06"]:
        raise RuntimeError("Tier 1 replay mismatch against results/certifier_eval.json")
    if ce.evaluate_tier2() != saved["tier2_doctrinal_D01_D11_and_C01"]:
        raise RuntimeError("Tier 2 replay mismatch against results/certifier_eval.json")

    def tag(obj: dict[str, Any]) -> str:
        return str(obj["value"]) if obj["status"] == "certified" else str(obj["status"])

    splits = saved["tier3_segregated_batch02_diagnostic"]["splits"]
    if len(splits) != 15:
        raise RuntimeError(f"Expected 15 archived splits, got {len(splits)}")

    # Evaluate all 3 input profiles x 2 assumption modes
    tallies: dict[tuple[str, str], dict[str, Counter[str]]] = {}
    ambig_samples: dict[tuple[str, str, str], list[int]] = {}
    directions = Counter(str(row["direction"]) for row in splits)
    same_dir_samples = [int(row["n"]) for row in splits if row["direction"] == "same"]

    for prof in ("original", "flagged_unknown", "dissent_masked"):
        for mode in ("unconstrained", "monotoneFarEnd"):
            tallies[(prof, mode)] = {
                "FullVotes3": Counter(),
                "PlainRefusal": Counter(),
                "SharedAgreement": Counter(),
            }
            for rule in ("FullVotes3", "PlainRefusal", "SharedAgreement"):
                ambig_samples[(prof, mode, rule)] = []

    for row in splits:
        s = list(row["archived_S"])
        d = list(row["archived_D"])
        q = int(row["q"])
        n_id = int(row["n"])
        r_orig = list(row["rho_archived"])
        r_n1 = list(row["rho_n1"])
        r_mask = r_orig[: len(s)] + ["?"] * len(d)
        for prof, rho in (("original", r_orig), ("flagged_unknown", r_n1), ("dissent_masked", r_mask)):
            for mode in ("unconstrained", "monotoneFarEnd"):
                out = ce.evaluate_single_case(s, d, q, mode, ("uncertified", None), rho)
                vote = tag(out["FullVotes3"])
                plain = tag(out["PlainRefusal"])
                shared = tag(out["SharedAgreement"])
                if vote != _direct_full_votes3(s, d, q, rho, far=(mode == "monotoneFarEnd")):
                    raise RuntimeError(f"Direct enumeration mismatch on n={n_id}, {prof}, {mode}")
                tallies[(prof, mode)]["FullVotes3"][vote] += 1
                tallies[(prof, mode)]["PlainRefusal"][plain] += 1
                tallies[(prof, mode)]["SharedAgreement"][shared] += 1
                if vote == "ambiguous":
                    ambig_samples[(prof, mode, "FullVotes3")].append(n_id)
                if plain == "ambiguous":
                    ambig_samples[(prof, mode, "PlainRefusal")].append(n_id)
                if shared == "ambiguous":
                    ambig_samples[(prof, mode, "SharedAgreement")].append(n_id)

    # Confirm original and flagged_unknown are identical across unconstrained & monotoneFarEnd
    for prof in ("original", "flagged_unknown"):
        if tallies[(prof, "unconstrained")] != tallies[(prof, "monotoneFarEnd")]:
            raise RuntimeError(f"Expected mode invariance for Tier 3 profile {prof}")

    def serialize_counts(c_map: dict[str, Counter[str]]) -> dict[str, dict[str, int]]:
        return {rule: dict(sorted(cnt.items())) for rule, cnt in c_map.items()}

    rows = [
        {
            "row_id": "original_either_mode",
            "label": "Original archived inputs (either mode)",
            "modes": ["unconstrained", "monotoneFarEnd"],
            "counts": serialize_counts(tallies[("original", "unconstrained")]),
        },
        {
            "row_id": "three_flagged_unknown_either_mode",
            "label": "Three flagged winning-bloc readings set to unknown (either mode)",
            "modes": ["unconstrained", "monotoneFarEnd"],
            "counts": serialize_counts(tallies[("flagged_unknown", "unconstrained")]),
            "ambiguous_sample_ids": {
                "FullVotes3": sorted(ambig_samples[("flagged_unknown", "unconstrained", "FullVotes3")]),
                "PlainRefusal": sorted(ambig_samples[("flagged_unknown", "unconstrained", "PlainRefusal")]),
                "SharedAgreement": sorted(ambig_samples[("flagged_unknown", "unconstrained", "SharedAgreement")]),
            },
        },
        {
            "row_id": "dissent_masked_unconstrained",
            "label": "Dissenting readings masked to unknown (Unconstrained)",
            "modes": ["unconstrained"],
            "counts": serialize_counts(tallies[("dissent_masked", "unconstrained")]),
        },
        {
            "row_id": "dissent_masked_monotone_farend",
            "label": "Dissenting readings masked to unknown (MonotoneFarEnd)",
            "modes": ["monotoneFarEnd"],
            "counts": serialize_counts(tallies[("dissent_masked", "monotoneFarEnd")]),
        },
    ]

    # Assert exact invariants
    if rows[0]["counts"] != {"FullVotes3": {"deny": 15}, "PlainRefusal": {"deny": 15}, "SharedAgreement": {"open": 15}}:
        raise RuntimeError(f"Unexpected Tier 3 original counts: {rows[0]['counts']}")
    if rows[1]["counts"] != {
        "FullVotes3": {"ambiguous": 1, "deny": 14},
        "PlainRefusal": {"ambiguous": 1, "deny": 14},
        "SharedAgreement": {"ambiguous": 3, "open": 12},
    }:
        raise RuntimeError(f"Unexpected Tier 3 flagged counts: {rows[1]['counts']}")
    if rows[2]["counts"] != {"FullVotes3": {"ambiguous": 15}, "PlainRefusal": {"deny": 15}, "SharedAgreement": {"open": 15}}:
        raise RuntimeError(f"Unexpected Tier 3 masked unconstrained counts: {rows[2]['counts']}")
    if rows[3]["counts"] != {"FullVotes3": {"deny": 15}, "PlainRefusal": {"deny": 15}, "SharedAgreement": {"open": 15}}:
        raise RuntimeError(f"Unexpected Tier 3 masked monotone counts: {rows[3]['counts']}")

    return {
        "tier1_and_tier2_python_replay_exact": True,
        "n_splits": len(splits),
        "recorded_directions": dict(sorted(directions.items())),
        "same_direction_sample_ids": sorted(same_dir_samples),
        "interpretation_note": (
            "Retrospective reconstruction uses the archived later disposition and bloc alignment with the later court; "
            "it cannot measure prospective predictive accuracy or identify which Marks rule the later court applied."
        ),
        "counterfactual_table": rows,
    }


REPRESENTATIVE_BENCHMARK_SPECS: list[dict[str, Any]] = [
    {
        "id": "three_unknown_blocs",
        "label": "S=(4,1), D=(4), 3 unknown blocs (unconstrained)",
        "S": [4, 1],
        "D": [4],
        "q": 5,
        "mode": "unconstrained",
    },
    {
        "id": "nine_singletons_5v4",
        "label": "S=(1,1,1,1,1), D=(1,1,1,1), 9 unknown singletons (unconstrained)",
        "S": [1, 1, 1, 1, 1],
        "D": [1, 1, 1, 1],
        "q": 5,
        "mode": "unconstrained",
    },
    {
        "id": "nine_winning_singletons",
        "label": "S=(1^9), D=(), 9 unknown winning singletons (unconstrained)",
        "S": [1, 1, 1, 1, 1, 1, 1, 1, 1],
        "D": [],
        "q": 5,
        "mode": "unconstrained",
    },
]


def check_enumeration_complexity_specs() -> dict[str, Any]:
    """Deterministically verify exact completion counts and complexity bounds for representative cases."""
    import certifier_eval as ce

    cases_out = []
    for spec in REPRESENTATIVE_BENCHMARK_SPECS:
        s = list(spec["S"])
        d = list(spec["D"])
        q = int(spec["q"])
        m_plus_k = len(s) + len(d)
        rho = ["?"] * m_plus_k
        ans = ce.evaluate_single_case(s, d, q, str(spec["mode"]), ("uncertified", None), rho)
        n_comp = int(ans["n_consistent"])
        if n_comp != (1 << m_plus_k):
            raise RuntimeError(f"Expected {1 << m_plus_k} completions for {spec['id']}, got {n_comp}")
        cases_out.append(
            {
                "id": spec["id"],
                "label": spec["label"],
                "S": s,
                "D": d,
                "q": q,
                "mode": spec["mode"],
                "n_unknown": m_plus_k,
                "n_consistent": n_comp,
                "candidate_masks": 1 << m_plus_k,
                "completion_pairs": n_comp * n_comp,
            }
        )
    return {
        "max_bench_size_modeled": 9,
        "max_completions_bound": 512,
        "complexity_note": (
            "Wall-clock runtime is machine- and interpreter-dependent; exhaustive resolving-subset search inspects up to "
            "2^|U(rho)| candidate masks against up to |C|^2 completion pairs (run with --benchmark for local timings)."
        ),
        "cases": cases_out,
    }


def run_enumeration_timing_benchmark(runs: int = 7) -> dict[str, Any]:
    """Measure local median wall-clock time (ms) of full evaluate_single_case after 1 warmup call."""
    import certifier_eval as ce

    results = []
    for spec in REPRESENTATIVE_BENCHMARK_SPECS:
        s = list(spec["S"])
        d = list(spec["D"])
        q = int(spec["q"])
        rho = ["?"] * (len(s) + len(d))
        # Warmup call
        ans = ce.evaluate_single_case(s, d, q, str(spec["mode"]), ("uncertified", None), rho)
        samples_ms: list[float] = []
        for _ in range(runs):
            t0 = time.perf_counter()
            ce.evaluate_single_case(s, d, q, str(spec["mode"]), ("uncertified", None), rho)
            samples_ms.append(1000.0 * (time.perf_counter() - t0))
        results.append(
            {
                "id": spec["id"],
                "S": s,
                "D": d,
                "n_consistent": int(ans["n_consistent"]),
                "runs": runs,
                "median_ms": round(statistics.median(samples_ms), 3),
                "min_ms": round(min(samples_ms), 3),
                "max_ms": round(max(samples_ms), 3),
            }
        )
    return {
        "python_version": platform.python_version(),
        "machine": platform.machine(),
        "runs_after_warmup": runs,
        "benchmarks": results,
    }


def build_sensitivity_v2(study_dir: Path = STUDY_DIR) -> dict[str, Any]:
    results_dir = study_dir / "results"
    thm2b = check_theorem_2b_finite_regression()
    comb_xcheck, primary_rates = verify_all_890_combinatorics_rows(results_dir)
    same_regime, drivers = compute_same_regime_bloc_sensitivities_and_drivers(results_dir, primary_rates)
    tier3_cf = compute_tier3_counterfactual_table(results_dir)
    enum_specs = check_enumeration_complexity_specs()
    return {
        "schema_version": "v2",
        "theorem_2b_finite_regression": thm2b,
        "combinatorics_890_crosscheck": comb_xcheck,
        "same_regime_bloc_size_sensitivity": same_regime,
        "census_drivers": drivers,
        "tier3_counterfactual_table": tier3_cf,
        "enumeration_complexity_specs": enum_specs,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Build or verify deterministic v2 sensitivity outputs.")
    parser.add_argument("--verify", action="store_true", help="Assert deterministic recomputation matches results/sensitivity_v2.json byte-for-byte.")
    parser.add_argument("--benchmark", action="store_true", help="Run local 7-call-after-warmup timing benchmark and print results.")
    parser.add_argument("--out", type=Path, default=RESULTS_DIR / "sensitivity_v2.json", help="Output JSON path.")
    args = parser.parse_args()

    payload = build_sensitivity_v2(STUDY_DIR)
    rendered = (json.dumps(payload, indent=2, sort_keys=True) + "\n").encode("utf-8")

    if args.verify:
        if not args.out.is_file():
            raise SystemExit(f"Missing {args.out}")
        if args.out.read_bytes() != rendered:
            raise SystemExit(f"Mismatch between recomputed sensitivity_v2 and {args.out}")
        print(
            f"OK: {args.out.name} verified byte-for-byte "
            f"(Thm 2(b) {payload['theorem_2b_finite_regression']['total_combinations']} checks / "
            f"0 guarded failures; 890/890 combinatorics rows; Gregg/Gardner same-regime sensitivity; "
            f"census drivers; 4-row Tier 3 table; enumeration specs)."
        )
    else:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_bytes(rendered)
        print(
            f"Wrote {args.out} ({len(rendered):,} bytes): "
            f"Thm 2(b) {payload['theorem_2b_finite_regression']['unmodified_printed_failures']}/"
            f"{payload['theorem_2b_finite_regression']['total_combinations']} unmodified failures vs 0 guarded; "
            f"Gregg-only CAP binary {payload['same_regime_bloc_size_sensitivity']['scenarios']['gregg_only']['citation_binary']['pct']:.3f}%; "
            f"both CAP binary {payload['same_regime_bloc_size_sensitivity']['scenarios']['both_alternatives']['citation_binary']['pct']:.3f}%."
        )

    if args.benchmark:
        bench = run_enumeration_timing_benchmark(runs=7)
        print(json.dumps(bench, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
