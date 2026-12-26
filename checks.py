"""Recount the model comparisons from the retained lineups and matched targets."""

import csv
from fractions import Fraction
from functools import cache
from itertools import combinations
import json
from pathlib import Path
from statistics import mean


def sized(total, limit):
    if not total:
        yield ()
    for seat in range(1, min(limit, total) + 1):
        for suffix in sized(total - seat, seat):
            yield (seat, *suffix)


@cache
def conflict(justices, blocs):
    """Use inclusion-exclusion on blocs absent from every non-unanimous grant set.

    Such a bloc can witness inclusion under the monotone-dissent assumption.
    Count sets with a witness, then subtract those with no grant at quota.
    The unanimous grant row is common to both counts and cancels.
    """
    favorable = possible = 0
    for missing in range(1, len(blocs) + 1):
        sign = 1 if missing % 2 else -1
        for available in combinations(blocs, len(blocs) - missing):
            sizes = [0]
            for seats in available:
                sizes += [k + seats for k in sizes]
            below = sum(2 * k <= justices for k in sizes)
            possible += sign * (1 << len(sizes))
            favorable += sign * ((1 << len(sizes)) - (1 << below))
    return Fraction(favorable, possible)


def compare(label, value, expected):
    formatted = f"{value * 100:.8f}%"
    assert formatted == expected, (label, formatted, expected)
    print(label, formatted)


def main():
    if not __debug__:
        raise SystemExit("Enable assertions.")
    with Path("results/v_primary_census.csv").open(encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f))
    observed = {r["caseId"]: (int(r["N"]), tuple(map(int, r["S"].split("-"))),
                              tuple(v for v in map(int, r["D"].split("-")) if v)) for r in rows}
    lineups = {(n, wins, losses) for n in range(5, 10) for k in range(n // 2 + 1, n + 1)
               for wins in sized(k, n // 2) for losses in sized(n - k, n)}
    distinct = set(observed.values())
    assert len(rows) == len(observed) == len(lineups) == 241
    assert len(distinct) == 75 and distinct <= lineups
    rates = {key: conflict(n, s) for key, (n, s, _) in observed.items()}
    all_mean = mean(conflict(n, s) for n, s, _ in lineups)
    compare("All admissible lineups", all_mean, "37.38798675%")
    compare("Distinct observed lineups", mean(conflict(n, s) for n, s, _ in distinct), "22.26897730%")
    compare("Census records", mean(rates.values()), "10.83687268%")

    matches = json.loads(Path("extensions/robustness.json").read_bytes())["opinion_target_sets"]
    targets = set().union(*matches)
    assert all(m and len(set(m)) == len(m) for m in matches)
    assert len(matches) == 188 < 200 and len(targets) == 55 and sum(map(len, matches)) == 240
    assert targets <= rates.keys()

    def proximity(values, drop=None):
        kept = [set(m) - {drop} for m in matches]
        return mean(mean(values[t] for t in m) for m in kept if m)

    gregg = "1975-173"
    assert observed[gregg] == (9, (3, 1, 1, 1, 1), (1, 1))
    compare("Proximity weighting", proximity(rates), "28.70686860%")
    compare("Alternative grouping in Gregg", proximity({**rates, gregg: conflict(9, (3, 3, 1))}), "11.96436598%")
    drops = {target: proximity(rates, target) for target in targets}
    assert {t for t in targets if drops[t] < all_mean / 2} == {gregg}
    compare("Omitting Gregg", drops[gregg], "8.76151533%")
    report = json.loads(Path("results/headline_summary.json").read_bytes())
    assert report["verdicts"] == {
        "H1": "Supported", "H2": "NotJudged", "H3": "NotJudged", "H4": "Supported",
        "H5_cite": "NotJudged", "H5_combined": "NotJudged", "H5_scdb": "Supported", "H6": "Inconclusive",
    }
    assert [len(json.loads(Path(f"results/{name}_headers_raw.json").read_bytes()))
            for name in ("h6_precision", "h6_fn")] == [10, 20]
    audit = json.loads(Path("results/top20_audit.json").read_bytes())
    assert len(audit["records"]) == 22 and audit["discrepancies"] == 9 and audit["stopping_rule_triggered"]
    print("Matched the recorded decisions. The AI-coded classifications remain inputs.")


if __name__ == "__main__":
    main()
