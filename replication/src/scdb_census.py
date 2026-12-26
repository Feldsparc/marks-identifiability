"""Deterministic SCDB 2026 Release 01 coalition reconstruction and H1/H4 census.

Implements frozen PROTOCOL.md §2 and §3.2 (global NONUNIQUE_REPORTER_KEY index) verbatim.
"""
from __future__ import annotations

from collections import Counter, defaultdict
import csv
import io
import math
from pathlib import Path
import re
import zipfile

from combinatorics import classify_regime

US_CITE_NORM_RE = re.compile(r"\b(\d{1,3})\s+U\.?\s*S\.?\s+(\d{1,4})\b")
SCT_CITE_NORM_RE = re.compile(r"\b(\d{2,3})\s+S\.?\s*Ct\.?\s+(\d{1,4})\b")
MARKS_EXCLUDED_KEYS = {("US", 430, 188), ("SCT", 97, 990)}
WILSON_Z = 1.959963984540054


def parse_pos_int(val: str | None) -> int | None:
    if val is None:
        return None
    s = val.strip()
    if not s or s.upper() == "NA":
        return None
    try:
        n = int(s)
    except ValueError:
        return None
    return n if n > 0 else None


def parse_nonneg_int(val: str | None) -> int | None:
    if val is None:
        return None
    s = val.strip()
    if not s or s.upper() == "NA":
        return None
    try:
        n = int(s)
    except ValueError:
        return None
    return n if n >= 0 else None


def norm_us_key(cite: str | None) -> tuple[str, int, int] | None:
    if not cite:
        return None
    m = US_CITE_NORM_RE.search(cite.strip())
    if not m:
        return None
    return ("US", int(m.group(1)), int(m.group(2)))


def norm_sct_key(cite: str | None) -> tuple[str, int, int] | None:
    if not cite:
        return None
    m = SCT_CITE_NORM_RE.search(cite.strip())
    if not m:
        return None
    return ("SCT", int(m.group(1)), int(m.group(2)))


def wilson_ci(k: int, n: int, z: float = WILSON_Z) -> dict[str, float]:
    if n <= 0:
        return {"k": k, "n": n, "p": 0.0, "lo": 0.0, "hi": 0.0}
    p = k / n
    z2 = z * z
    denom = 1.0 + z2 / n
    center = (p + z2 / (2.0 * n)) / denom
    margin = (z * math.sqrt(p * (1.0 - p) / n + z2 / (4.0 * n * n))) / denom
    return {
        "k": k,
        "n": n,
        "p": p,
        "lo": max(0.0, center - margin),
        "hi": min(1.0, center + margin),
    }


class UnionFind:
    def __init__(self, items: list[int]) -> None:
        self.parent = {x: x for x in items}

    def find(self, x: int) -> int:
        while self.parent[x] != x:
            self.parent[x] = self.parent[self.parent[x]]
            x = self.parent[x]
        return x

    def union(self, a: int, b: int) -> None:
        ra, rb = self.find(a), self.find(b)
        if ra != rb:
            if ra < rb:
                self.parent[rb] = ra
            else:
                self.parent[ra] = rb

    def components(self) -> list[list[int]]:
        groups: dict[int, list[int]] = defaultdict(list)
        for x in sorted(self.parent):
            groups[self.find(x)].append(x)
        comps = [sorted(v) for v in groups.values()]
        comps.sort(key=lambda c: (-len(c), c[0]))
        return comps


def read_zipped_csv(zip_path: Path) -> list[dict[str, str]]:
    with zipfile.ZipFile(zip_path) as zf:
        csv_names = [n for n in zf.namelist() if n.lower().endswith(".csv") and not n.startswith("__MACOSX")]
        assert len(csv_names) == 1, f"Expected 1 CSV in {zip_path}, found {csv_names}"
        raw = zf.read(csv_names[0])
        text = raw.decode("utf-8-sig", errors="replace")
        return list(csv.DictReader(io.StringIO(text)))


def reconstruct_side_S(
    j_rows: dict[int, dict[str, str]],
    s_ids: list[int],
    maj_writer: int | None,
    strict_author: bool,
) -> list[list[int]]:
    """Exact PROTOCOL.md §2.3 union-find reconstruction on judgment side S."""
    s_set = set(s_ids)
    uf = UnionFind(s_ids)

    lead_votes = {"1"} if strict_author else {"1", "3"}
    lead_set = {j for j in s_ids if j_rows[j]["vote"].strip() in lead_votes}
    if maj_writer is not None and maj_writer in s_set:
        lead_set.add(maj_writer)

    lead_sorted = sorted(lead_set)
    for j in lead_sorted[1:]:
        uf.union(lead_sorted[0], j)

    rem = sorted(s_set - lead_set)
    authors_r = {j for j in rem if j_rows[j]["opinion"].strip() in {"2", "3"}}
    targets = lead_set | authors_r

    # Symmetric co-author merging across ALL of S (opinion == "3")
    for j in s_ids:
        if j_rows[j]["opinion"].strip() != "3":
            continue
        for field in ("firstAgreement", "secondAgreement"):
            t = parse_pos_int(j_rows[j].get(field))
            if t is not None and t in s_set and j_rows[t]["opinion"].strip() == "3":
                uf.union(j, t)

    # Non-author pointer resolution for j in R \ A_R
    for j in sorted(set(rem) - authors_r):
        cur = j
        visited = {j}
        last_non_author: int | None = None
        hit_target = False
        for _ in range(len(s_ids)):
            t1 = parse_pos_int(j_rows[cur].get("firstAgreement"))
            t2 = parse_pos_int(j_rows[cur].get("secondAgreement"))
            nxt = t1 if (t1 is not None and t1 in s_set) else (t2 if (t2 is not None and t2 in s_set) else None)
            if nxt is None:
                break
            if nxt in targets:
                uf.union(j, nxt)
                hit_target = True
                break
            if nxt in visited:
                break
            last_non_author = nxt
            visited.add(nxt)
            cur = nxt
        if not hit_target and last_non_author is not None:
            uf.union(j, last_non_author)

    comps = uf.components()
    # Hard partition invariants
    flat = [x for c in comps for x in c]
    assert len(flat) == len(s_ids) and set(flat) == s_set
    assert all(len(c) >= 1 for c in comps)
    return comps


def reconstruct_side_D(
    j_rows: dict[int, dict[str, str]],
    d_ids: list[int],
    merge_silent_dissent: bool,
) -> list[list[int]]:
    """Exact PROTOCOL.md §2.3 union-find reconstruction on dissenting side D."""
    d_set = set(d_ids)
    uf = UnionFind(d_ids)

    authors_d = {j for j in d_ids if j_rows[j]["opinion"].strip() in {"2", "3"}}

    # Co-author merging across A_D (opinion == "3")
    for j in sorted(authors_d):
        if j_rows[j]["opinion"].strip() != "3":
            continue
        for field in ("firstAgreement", "secondAgreement"):
            t = parse_pos_int(j_rows[j].get(field))
            if t is not None and t in authors_d and j_rows[t]["opinion"].strip() == "3":
                uf.union(j, t)

    # Non-author pointer resolution for j in D \ A_D
    for j in sorted(d_set - authors_d):
        cur = j
        visited = {j}
        last_non_author: int | None = None
        hit_target = False
        for _ in range(len(d_ids)):
            t1 = parse_pos_int(j_rows[cur].get("firstAgreement"))
            t2 = parse_pos_int(j_rows[cur].get("secondAgreement"))
            nxt = t1 if (t1 is not None and t1 in d_set) else (t2 if (t2 is not None and t2 in d_set) else None)
            if nxt is None:
                break
            if nxt in authors_d:
                uf.union(j, nxt)
                hit_target = True
                break
            if nxt in visited:
                break
            last_non_author = nxt
            visited.add(nxt)
            cur = nxt
        if not hit_target and last_non_author is not None:
            uf.union(j, last_non_author)

    if merge_silent_dissent and authors_d:
        author_roots = {uf.find(a) for a in authors_d}
        if len(author_roots) == 1:
            sole_root = next(iter(author_roots))
            for j in sorted(d_set - authors_d):
                t1 = parse_pos_int(j_rows[j].get("firstAgreement"))
                t2 = parse_pos_int(j_rows[j].get("secondAgreement"))
                if (t1 is None or t1 not in d_set) and (t2 is None or t2 not in d_set):
                    uf.union(j, sole_root)

    comps = uf.components()
    flat = [x for c in comps for x in c]
    assert len(flat) == len(d_ids) and set(flat) == d_set
    assert all(len(c) >= 1 for c in comps)
    return comps


def build_global_key_index(case_rows: list[dict[str, str]]) -> dict[str, object]:
    """Exact PROTOCOL.md §3.2 global SCDB starting-page key index with unconditional collision exclusion."""
    key_to_cases: dict[tuple[str, int, int], set[str]] = defaultdict(set)
    for row in case_rows:
        cid = row["caseId"].strip()
        for k in (norm_us_key(row.get("usCite")), norm_sct_key(row.get("sctCite"))):
            if k is not None and k not in MARKS_EXCLUDED_KEYS:
                key_to_cases[k].add(cid)

    unique_map: dict[tuple[str, int, int], str] = {}
    nonunique: dict[str, list[str]] = {}
    for k, cids in sorted(key_to_cases.items()):
        if len(cids) == 1:
            unique_map[k] = next(iter(cids))
        else:
            nonunique[f"{k[0]}:{k[1]}:{k[2]}"] = sorted(cids)
    return {
        "unique_map": unique_map,
        "nonunique_keys": nonunique,
        "n_unique_keys": len(unique_map),
        "n_nonunique_keys": len(nonunique),
    }


def evaluate_scdb_census(case_zip: Path, justice_zip: Path) -> dict[str, object]:
    """Run complete SCDB 2026 Release 01 reconstruction across all three partition variants."""
    case_rows = read_zipped_csv(case_zip)
    justice_rows = read_zipped_csv(justice_zip)

    global_index = build_global_key_index(case_rows)
    dt7_cases = [r for r in case_rows if r.get("decisionType", "").strip() == "7"]
    dt7_ids = {r["caseId"].strip() for r in dt7_cases}

    j_by_case: dict[str, list[dict[str, str]]] = defaultdict(list)
    for jr in justice_rows:
        cid = jr.get("caseId", "").strip()
        if cid in dt7_ids:
            j_by_case[cid].append(jr)

    audit = {
        "total_scdb_cases": len(case_rows),
        "total_decisionType_7": len(dt7_cases),
        "exact_duplicate_justice_rows_collapsed": 0,
        "non_participating_justice_rows_excluded": 0,
        "global_unique_reporter_keys": global_index["n_unique_keys"],
        "global_nonunique_reporter_keys": global_index["n_nonunique_keys"],
        "nonunique_dt7_keys": [],
    }
    nonunique_key_set = {
        (parts[0], int(parts[1]), int(parts[2]))
        for parts in (k.split(":") for k in global_index["nonunique_keys"])
    }

    anomalies: list[dict[str, object]] = []
    v_primary: list[dict[str, object]] = []
    variant_valid: dict[str, list[dict[str, object]]] = {
        "P_primary": [],
        "P_strict_author": [],
        "P_merge_silent_dissent": [],
    }

    for crow in sorted(dt7_cases, key=lambda r: r["caseId"].strip()):
        cid = crow["caseId"].strip()
        us_cite = crow.get("usCite", "").strip()
        sct_cite = crow.get("sctCite", "").strip()
        us_key = norm_us_key(us_cite)
        sct_key = norm_sct_key(sct_cite)
        if us_key in nonunique_key_set:
            audit["nonunique_dt7_keys"].append({"caseId": cid, "key": f"{us_key[0]}:{us_key[1]}:{us_key[2]}", "usCite": us_cite})
        if sct_key in nonunique_key_set:
            audit["nonunique_dt7_keys"].append({"caseId": cid, "key": f"{sct_key[0]}:{sct_key[1]}:{sct_key[2]}", "sctCite": sct_cite})

        raw_j = j_by_case.get(cid, [])
        if not raw_j:
            anomalies.append({"caseId": cid, "usCite": us_cite, "caseName": crow.get("caseName", ""), "code": "NO_JUSTICE_ROWS"})
            continue

        # §2.1 Strict malformed justice ID pre-check
        malformed = False
        parsed_rows: list[tuple[int, dict[str, str]]] = []
        for jr in raw_j:
            jid = parse_pos_int(jr.get("justice"))
            if jid is None:
                malformed = True
                break
            parsed_rows.append((jid, jr))
        if malformed:
            anomalies.append({"caseId": cid, "usCite": us_cite, "caseName": crow.get("caseName", ""), "code": "MALFORMED_JUSTICE_ID"})
            continue

        # Group by positive integer justice ID & check duplicates
        dedup_j: dict[int, dict[str, str]] = {}
        conflict_dup = False
        for jid, jr in parsed_rows:
            sig = tuple(jr.get(col, "").strip() for col in ("majority", "vote", "opinion", "firstAgreement", "secondAgreement"))
            if jid in dedup_j:
                prev_sig = tuple(dedup_j[jid].get(col, "").strip() for col in ("majority", "vote", "opinion", "firstAgreement", "secondAgreement"))
                if sig != prev_sig:
                    conflict_dup = True
                    break
                audit["exact_duplicate_justice_rows_collapsed"] += 1
            else:
                dedup_j[jid] = jr
        if conflict_dup:
            anomalies.append({"caseId": cid, "usCite": us_cite, "caseName": crow.get("caseName", ""), "code": "CONFLICTING_DUPLICATE_JUSTICE"})
            continue

        # §2.2 Participating Justices & hard vote-count invariant
        s_ids: list[int] = []
        d_ids: list[int] = []
        for jid in sorted(dedup_j):
            jr = dedup_j[jid]
            maj = jr.get("majority", "").strip()
            vote = jr.get("vote", "").strip()
            if maj in {"1", "2"} and vote not in {"6", "7"}:
                if maj == "2":
                    s_ids.append(jid)
                else:
                    d_ids.append(jid)
            else:
                audit["non_participating_justice_rows_excluded"] += 1

        maj_votes = parse_nonneg_int(crow.get("majVotes"))
        min_votes = parse_nonneg_int(crow.get("minVotes"))
        if maj_votes is None or min_votes is None or len(s_ids) != maj_votes or len(d_ids) != min_votes:
            anomalies.append(
                {
                    "caseId": cid,
                    "usCite": us_cite,
                    "caseName": crow.get("caseName", ""),
                    "code": "VOTE_COUNT_MISMATCH",
                    "detail": {"S": len(s_ids), "D": len(d_ids), "majVotes": maj_votes, "minVotes": min_votes},
                }
            )
            continue

        maj_writer = parse_pos_int(crow.get("majOpinWriter"))
        n = len(s_ids) + len(d_ids)

        # Reconstruct all 3 variants
        var_results: dict[str, dict[str, object]] = {}
        for vname, strict_a, merge_d in (
            ("P_primary", False, False),
            ("P_strict_author", True, False),
            ("P_merge_silent_dissent", False, True),
        ):
            s_comps = reconstruct_side_S(dedup_j, s_ids, maj_writer, strict_author=strict_a)
            d_comps = reconstruct_side_D(dedup_j, d_ids, merge_silent_dissent=merge_d)
            w_s = tuple(sorted((len(c) for c in s_comps), reverse=True))
            w_d = tuple(sorted((len(c) for c in d_comps), reverse=True))
            assert sum(w_s) == len(s_ids) and sum(w_d) == len(d_ids)
            var_results[vname] = {"S_comps": s_comps, "D_comps": d_comps, "w_s": w_s, "w_d": w_d}

        # Check admission filter on each variant
        if n not in (5, 6, 7, 8, 9):
            anomalies.append(
                {
                    "caseId": cid,
                    "usCite": us_cite,
                    "caseName": crow.get("caseName", ""),
                    "code": "BENCH_OUT_OF_RANGE",
                    "detail": {"N": n, "S": list(var_results["P_primary"]["w_s"]), "D": list(var_results["P_primary"]["w_d"])},
                }
            )
            continue

        q = n // 2 + 1
        for vname, vres in var_results.items():
            w_s: tuple[int, ...] = vres["w_s"]  # type: ignore[assignment]
            w_d: tuple[int, ...] = vres["w_d"]  # type: ignore[assignment]
            fail_code = None
            if sum(w_s) < q:
                fail_code = "BELOW_QUORUM"
            elif max(w_s) >= q:
                fail_code = "SINGLE_BLOC_MAJORITY"
            elif len(w_s) < 2:
                fail_code = "FEWER_THAN_TWO_WINNING_BLOCS"

            if fail_code is not None:
                if vname == "P_primary":
                    anomalies.append(
                        {
                            "caseId": cid,
                            "usCite": us_cite,
                            "caseName": crow.get("caseName", ""),
                            "term": crow.get("term", "").strip(),
                            "code": fail_code,
                            "detail": {"N": n, "q": q, "S": list(w_s), "D": list(w_d)},
                        }
                    )
                continue

            reg = classify_regime(w_s, w_d, q)
            rec = {
                "caseId": cid,
                "term": crow.get("term", "").strip(),
                "dateDecision": crow.get("dateDecision", "").strip(),
                "docket": crow.get("docket", "").strip(),
                "usCite": us_cite,
                "sctCite": sct_cite,
                "caseName": crow.get("caseName", "").strip(),
                "S": list(w_s),
                "D": list(w_d),
                "S_justices": vres["S_comps"],
                "D_justices": vres["D_comps"],
                "lineup_key": f"{'-'.join(map(str, w_s))}|{'-'.join(map(str, w_d)) if w_d else '0'}",
                **reg,
            }
            variant_valid[vname].append(rec)
            if vname == "P_primary":
                v_primary.append(rec)

    def summarize_variant(records: list[dict[str, object]]) -> dict[str, object]:
        n_tot = len(records)
        reg_counts = Counter(r["regime"] for r in records)
        sub_counts = Counter(r["sub_regime"] for r in records)
        parity_counts = Counter(r["parity"] for r in records)
        n_counts = Counter(r["N"] for r in records)
        ab = reg_counts["A"] + reg_counts["B"]
        abd2 = ab + sub_counts["D2"]
        c_cnt = reg_counts["C"]
        not_a = n_tot - reg_counts["A"]
        ci_ab = wilson_ci(ab, n_tot)
        ci_abd2 = wilson_ci(abd2, n_tot)
        ci_c = wilson_ci(c_cnt, n_tot)
        ci_not_a = wilson_ci(not_a, n_tot)

        # Exact MECE H1 and H4 verdicts (DESIGN.md §5)
        if n_tot < 20:
            h1_verdict = "NotJudged"
            h4_verdict = "NotJudged"
        else:
            if ci_ab["lo"] > 0.50 and ci_c["hi"] < 0.35:
                h1_verdict = "Supported"
            elif ci_ab["hi"] <= 0.50 or ci_c["lo"] >= 0.35:
                h1_verdict = "Falsified"
            else:
                h1_verdict = "Inconclusive"

            if ci_not_a["lo"] > 0.25:
                h4_verdict = "Supported"
            elif ci_not_a["hi"] <= 0.25:
                h4_verdict = "Falsified"
            else:
                h4_verdict = "Inconclusive"

        return {
            "n_valid": n_tot,
            "regime_counts": {k: reg_counts.get(k, 0) for k in ("A", "B", "C", "D")},
            "sub_regime_counts": {k: sub_counts.get(k, 0) for k in ("A", "B", "C1", "C2", "D1", "D2")},
            "parity_counts": {k: parity_counts.get(k, 0) for k in ("odd", "even")},
            "bench_size_counts": {str(k): n_counts.get(k, 0) for k in (5, 6, 7, 8, 9)},
            "AB_wilson": ci_ab,
            "ABD2_wilson": ci_abd2,
            "C_wilson": ci_c,
            "notA_wilson": ci_not_a,
            "H1_verdict": h1_verdict,
            "H4_verdict": h4_verdict,
        }

    anomaly_counts = Counter(a["code"] for a in anomalies)
    summaries = {v: summarize_variant(recs) for v, recs in variant_valid.items()}

    # Agreement matrix between P_primary and sensitivities on shared valid cases
    prim_by_id = {r["caseId"]: r for r in v_primary}
    variant_shifts: dict[str, dict[str, int]] = {}
    for vname in ("P_strict_author", "P_merge_silent_dissent"):
        v_by_id = {r["caseId"]: r for r in variant_valid[vname]}
        shared = set(prim_by_id) & set(v_by_id)
        same_regime = sum(1 for cid in shared if prim_by_id[cid]["regime"] == v_by_id[cid]["regime"])
        same_sub = sum(1 for cid in shared if prim_by_id[cid]["sub_regime"] == v_by_id[cid]["sub_regime"])
        variant_shifts[vname] = {
            "shared_valid": len(shared),
            "only_in_primary": len(set(prim_by_id) - set(v_by_id)),
            "only_in_variant": len(set(v_by_id) - set(prim_by_id)),
            "same_regime_on_shared": same_regime,
            "same_sub_regime_on_shared": same_sub,
        }

    return {
        "audit": audit,
        "anomaly_summary": dict(sorted(anomaly_counts.items())),
        "anomalies": anomalies,
        "summaries": summaries,
        "variant_shifts": variant_shifts,
        "V_primary": v_primary,
        "variant_valid": variant_valid,
        "global_index": global_index,
        "case_rows": case_rows,
    }
