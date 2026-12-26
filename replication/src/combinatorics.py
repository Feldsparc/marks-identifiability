"""Exact Fraction inclusion-exclusion combinatorics for Marks identifiability (H5, T8).

Implements frozen PROTOCOL.md §4:
- U_all_5_9: all 241 valid unordered positive-integer partition lineups across N in {5,6,7,8,9}
- U_9_all: all 112 valid 9-Justice lineups
- U_55: exact 55 lineups from Batch 02 / External Audit opinions.py (N in {8,9}, |S|+|D| in {3,4})
- Binary conflict (MarksSubset=Deny vs binary Votes=Grant) and 3-valued divergence
  (MarksSubset=Deny vs FullVotes3 in {Grant, Tie}), with and without singleton {v0}.
"""
from __future__ import annotations

from fractions import Fraction
from itertools import combinations, product
from typing import Iterator


def integer_partitions_desc(n: int, max_part: int | None = None) -> Iterator[tuple[int, ...]]:
    """Yield all non-increasing positive integer partitions of n with parts <= max_part."""
    if n == 0:
        yield ()
        return
    hi = n if max_part is None else min(n, max_part)
    for first in range(hi, 0, -1):
        for rest in integer_partitions_desc(n - first, first):
            yield (first,) + rest


def valid_lineups(bench_sizes: tuple[int, ...] = (5, 6, 7, 8, 9)) -> list[tuple[tuple[int, ...], tuple[int, ...], int]]:
    """Return sorted list of all valid unordered fractured lineups (S, D, q)."""
    out: list[tuple[tuple[int, ...], tuple[int, ...], int]] = []
    for n in bench_sizes:
        q = n // 2 + 1
        for win_sum in range(q, n + 1):
            diss_sum = n - win_sum
            for win in integer_partitions_desc(win_sum, max_part=q - 1):
                if len(win) < 2:
                    continue
                for diss in integer_partitions_desc(diss_sum):
                    out.append((win, diss, q))
    out.sort(key=lambda t: (sum(t[0]) + sum(t[1]), len(t[0]), len(t[1]), t[0], t[1]))
    return out


def lineups_u55() -> list[tuple[tuple[int, ...], tuple[int, ...], int]]:
    """Exact 55 lineups from Batch 02 marks.py and External Audit opinions.py."""
    out = [
        (win, diss, q)
        for win, diss, q in valid_lineups((8, 9))
        if len(win) + len(diss) in (3, 4) and len(diss) >= 1 and max(diss) <= 4
    ]
    # Note: opinions.py uses reps(range(1,5), opinions-w), so every diss bloc is <= 4 and |D| >= 0.
    # Let's match opinions.py's exact generator directly so zero discrepancy is possible:
    exact: list[tuple[tuple[int, ...], tuple[int, ...], int]] = []
    for total in (8, 9):
        q = total // 2 + 1
        for opinions in (3, 4):
            for w in range(2, opinions + 1):
                d_cnt = opinions - w
                for win_sum in range(q, total + 1):
                    diss_sum = total - win_sum
                    for win in integer_partitions_desc(win_sum, max_part=4):
                        if len(win) != w:
                            continue
                        if d_cnt == 0:
                            if diss_sum == 0:
                                exact.append((win, (), q))
                        else:
                            for diss in integer_partitions_desc(diss_sum, max_part=4):
                                if len(diss) == d_cnt:
                                    exact.append((win, diss, q))
    exact.sort(key=lambda t: (sum(t[0]) + sum(t[1]), len(t[0]), len(t[1]), t[0], t[1]))
    return exact


def has_proper_subset_sum(weights: tuple[int, ...], target: int) -> bool:
    """True iff some proper subset of weights (at least one element omitted) sums to target."""
    m = len(weights)
    for r in range(m):  # r < m ensures proper subset
        for comb in combinations(weights, r):
            if sum(comb) == target:
                return True
    return False


def classify_regime(win: tuple[int, ...], diss: tuple[int, ...], q: int) -> dict[str, object]:
    """Exact MECE 4-regime structural classification matching Lean MarksCore.lean."""
    n = sum(win) + sum(diss)
    assert n + 1 == 2 * q or n + 2 == 2 * q, f"Invalid bench/quorum: N={n}, q={q}"
    parity = "odd" if n + 1 == 2 * q else "even"
    needed = (sum(win) >= q) and all(sum(win) < q + w for w in win)
    if not needed:
        regime = "C"
        sub_regime = "C2" if len(diss) == 0 else "C1"
    elif parity == "odd":
        assert len(diss) >= 1, "Odd unanimous fracture cannot be Needed (T3)"
        regime = "A" if len(diss) == 1 else "B"
        sub_regime = regime
    else:
        regime = "D"
        sub_regime = "D1" if has_proper_subset_sum(win, q - 1) else "D2"
    return {
        "N": n,
        "q": q,
        "parity": parity,
        "needed": needed,
        "regime": regime,
        "sub_regime": sub_regime,
        "monotone_non_identifiable_3val": sub_regime in ("A", "B", "D2"),
    }


def lineup_counts_ie(
    win: tuple[int, ...],
    diss: tuple[int, ...],
    q: int,
    require_far: bool = True,
    include_singleton_v0: bool = True,
) -> dict[str, int]:
    """Exact inclusion-exclusion counts for a single lineup (S, D, q).

    Returns exact integer counts:
      total_spaces: opinion spaces containing v0 (minus 1 if not include_singleton_v0)
      subset_defined: opinion spaces with at least one nested winning bloc
      binary_conflicts: subset-defined spaces where MarksSubset=Deny and binary Votes=Grant
      tri_divergences: subset-defined spaces where MarksSubset=Deny and FullVotes3 in {Grant, Tie}
      tie_only_divergences: tri_divergences - binary_conflicts (even-bench Tie-only spaces)
    """
    w = len(win)
    d = len(diss)
    sizes = win + diss
    n = sum(sizes)
    is_even = (n + 2 == 2 * q)
    v0 = tuple([True] * w + [False] * d)

    patterns = [
        x
        for x in product((False, True), repeat=w + d)
        if (not require_far) or (not any(x[w:])) or all(x[:w])
    ]
    assert v0 in patterns

    def space_count(xs: list[tuple[bool, ...]]) -> int:
        # Subsets of xs containing v0; subtract 1 if excluding singleton {v0}.
        base = 1 << (len(xs) - 1)
        return base if include_singleton_v0 else base - 1

    def votes_grant(x: tuple[bool, ...]) -> bool:
        return sum(v * sz for v, sz in zip(x, sizes)) >= q

    def votes_grant_or_tie(x: tuple[bool, ...]) -> bool:
        y = sum(v * sz for v, sz in zip(x, sizes))
        return y >= (q - 1 if is_even else q)

    subset_defined = 0
    bin_conf = 0
    tri_div = 0

    for r in range(1, w + 1):
        sign = 1 if r % 2 == 1 else -1
        for js in combinations(range(w), r):
            # Opinion spaces where EVERY j in js is nested
            ok = [x for x in patterns if all(x[:w]) or not any(x[j] for j in js)]
            # When nested, all j in js coincide on ok; evaluate js[0]
            match_bin = [x for x in ok if x[js[0]] == votes_grant(x)]
            match_tri = [x for x in ok if x[js[0]] == votes_grant_or_tie(x)]
            c_ok = space_count(ok)
            subset_defined += sign * c_ok
            bin_conf += sign * (c_ok - space_count(match_bin))
            tri_div += sign * (c_ok - space_count(match_tri))

    return {
        "total_spaces": space_count(patterns),
        "subset_defined": subset_defined,
        "binary_conflicts": bin_conf,
        "tri_divergences": tri_div,
        "tie_only_divergences": tri_div - bin_conf,
    }


def lineup_counts_bruteforce(
    win: tuple[int, ...],
    diss: tuple[int, ...],
    q: int,
    require_far: bool = True,
    include_singleton_v0: bool = True,
) -> dict[str, int]:
    """Direct brute-force enumeration over all opinion spaces containing v0 (for unit testing)."""
    w = len(win)
    d = len(diss)
    sizes = win + diss
    n = sum(sizes)
    is_even = (n + 2 == 2 * q)
    v0 = tuple([True] * w + [False] * d)

    patterns = [
        x
        for x in product((False, True), repeat=w + d)
        if (not require_far) or (not any(x[w:])) or all(x[:w])
    ]
    others = [x for x in patterns if x != v0]
    m = len(others)
    assert m <= 16, f"Too many patterns ({m+1}) for brute force"

    total = 0
    sub_def = 0
    bin_conf = 0
    tri_div = 0

    start_mask = 0 if include_singleton_v0 else 1
    for mask in range(start_mask, 1 << m):
        space = [v0] + [others[i] for i in range(m) if (mask >> i) & 1]
        total += 1
        nested_js = [j for j in range(w) if all((not x[j]) or all(x[:w]) for x in space)]
        if not nested_js:
            continue
        sub_def += 1
        k = nested_js[0]
        has_bin = any(x[k] != (sum(v * sz for v, sz in zip(x, sizes)) >= q) for x in space)
        has_tri = any(
            x[k] != (sum(v * sz for v, sz in zip(x, sizes)) >= (q - 1 if is_even else q))
            for x in space
        )
        if has_bin:
            bin_conf += 1
        if has_tri:
            tri_div += 1

    return {
        "total_spaces": total,
        "subset_defined": sub_def,
        "binary_conflicts": bin_conf,
        "tri_divergences": tri_div,
        "tie_only_divergences": tri_div - bin_conf,
    }


def compute_universe_table(
    lineups: list[tuple[tuple[int, ...], tuple[int, ...], int]],
    require_far: bool = True,
    include_singleton_v0: bool = True,
) -> dict[str, object]:
    """Compute exact Fraction metrics across a universe of lineups."""
    rows = []
    bin_rates: list[Fraction] = []
    tri_rates: list[Fraction] = []
    sum_total = 0
    sum_sub = 0
    sum_bin = 0
    sum_tri = 0

    for win, diss, q in lineups:
        reg = classify_regime(win, diss, q)
        cnt = lineup_counts_ie(win, diss, q, require_far=require_far, include_singleton_v0=include_singleton_v0)
        sub = cnt["subset_defined"]
        rate_bin = Fraction(cnt["binary_conflicts"], sub) if sub > 0 else Fraction(0)
        rate_tri = Fraction(cnt["tri_divergences"], sub) if sub > 0 else Fraction(0)
        bin_rates.append(rate_bin)
        tri_rates.append(rate_tri)
        sum_total += cnt["total_spaces"]
        sum_sub += sub
        sum_bin += cnt["binary_conflicts"]
        sum_tri += cnt["tri_divergences"]
        rows.append(
            {
                "S": list(win),
                "D": list(diss),
                "q": q,
                "key": f"{'-'.join(map(str, win))}|{'-'.join(map(str, diss)) if diss else '0'}",
                **reg,
                **cnt,
                "binary_rate_num": rate_bin.numerator,
                "binary_rate_den": rate_bin.denominator,
                "binary_rate_float": float(rate_bin),
                "tri_rate_num": rate_tri.numerator,
                "tri_rate_den": rate_tri.denominator,
                "tri_rate_float": float(rate_tri),
            }
        )

    mean_bin = sum(bin_rates, Fraction(0)) / len(bin_rates)
    mean_tri = sum(tri_rates, Fraction(0)) / len(tri_rates)
    ratio_bin = Fraction(sum_bin, sum_sub) if sum_sub > 0 else Fraction(0)
    ratio_tri = Fraction(sum_tri, sum_sub) if sum_sub > 0 else Fraction(0)

    return {
        "n_lineups": len(rows),
        "require_far": require_far,
        "include_singleton_v0": include_singleton_v0,
        "sum_total_spaces": sum_total,
        "sum_subset_defined": sum_sub,
        "sum_binary_conflicts": sum_bin,
        "sum_tri_divergences": sum_tri,
        "unweighted_mean_binary": {
            "num": mean_bin.numerator,
            "den": mean_bin.denominator,
            "float": float(mean_bin),
        },
        "half_threshold_binary": {
            "num": (mean_bin / 2).numerator,
            "den": (mean_bin / 2).denominator,
            "float": float(mean_bin / 2),
        },
        "unweighted_mean_tri": {
            "num": mean_tri.numerator,
            "den": mean_tri.denominator,
            "float": float(mean_tri),
        },
        "ratio_of_sums_binary": {
            "num": ratio_bin.numerator,
            "den": ratio_bin.denominator,
            "float": float(ratio_bin),
        },
        "ratio_of_sums_tri": {
            "num": ratio_tri.numerator,
            "den": ratio_tri.denominator,
            "float": float(ratio_tri),
        },
        "rows": rows,
    }


def build_all_combinatorics() -> dict[str, object]:
    """Compute primary U_all_5_9 (241), U_9_all (112), and U_55 (55) tables."""
    u_all = valid_lineups((5, 6, 7, 8, 9))
    u_9 = valid_lineups((9,))
    u_55 = lineups_u55()
    assert len(u_all) == 241, f"Expected 241 lineups in U_all_5_9, got {len(u_all)}"
    assert len(u_9) == 112, f"Expected 112 lineups in U_9_all, got {len(u_9)}"
    assert len(u_55) == 55, f"Expected 55 lineups in U_55, got {len(u_55)}"

    u55_far = compute_universe_table(u_55, require_far=True, include_singleton_v0=True)
    assert u55_far["sum_total_spaces"] == 268656
    assert u55_far["sum_subset_defined"] == 9868
    assert u55_far["sum_binary_conflicts"] == 6128

    return {
        "U_all_5_9_far_v0": compute_universe_table(u_all, require_far=True, include_singleton_v0=True),
        "U_all_5_9_far_nov0": compute_universe_table(u_all, require_far=True, include_singleton_v0=False),
        "U_all_5_9_unconstrained_v0": compute_universe_table(u_all, require_far=False, include_singleton_v0=True),
        "U_9_all_far_v0": compute_universe_table(u_9, require_far=True, include_singleton_v0=True),
        "U_55_far_v0": u55_far,
    }
