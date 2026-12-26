"""Deterministic appellate Marks citation extraction, H6 screening, and H2/H3/H5/H6 evaluation.

Implements frozen PROTOCOL.md §2.5, §3, §4, and §5 verbatim:
- CAP F.2d (vols 540-999, decision_date >= 1977-03-01) & CAP F.3d (vols 1-935, 1977-03-01..2019-08-31)
- CourtListener opinions.sqlite (table `opinion`, full 1977-03-01..2026-09-30 & post-CAP 2019-09-01..2026-09-30)
- Exact CAP_CIRCUITS, SEP_HEADER_RE, MARKS_RE, DIVIDED_RE, US_START_RE, SCT_START_RE
- Unconditional global SCDB NONUNIQUE_REPORTER_KEY exclusion
- Deterministic CAP U.S. Reports (us-329..572.zip) selector + H6 screen + strictly separate L_H6_primary / L_H6_audit_neg
- Lead-decision cluster bootstrap (B=10,000, seed=20261224, Type-7 percentile) + opinion-level bootstrap sensitivity
- Exact Fraction H5 evaluation (SCDB arm, citation arm, combined MECE verdict, sensitivities)
- Exact §2.5 Top-A official header extraction + H6 precision & false-negative audit header extraction.
"""
from __future__ import annotations

from collections import Counter, defaultdict
from fractions import Fraction
import json
from pathlib import Path
import random
import re
import sqlite3
from typing import Any
import zipfile

from scdb_census import MARKS_EXCLUDED_KEYS, norm_sct_key, norm_us_key

CAP_CIRCUITS = {
    "1st Cir.", "2d Cir.", "2nd Cir.", "3d Cir.", "3rd Cir.",
    "4th Cir.", "5th Cir.", "6th Cir.", "7th Cir.", "8th Cir.",
    "9th Cir.", "10th Cir.", "11th Cir.", "D.C. Cir.", "Fed. Cir.",
    "C.A.D.C.", "C.A.Fed.",
}

CL_CIRCUITS = (
    "ca1", "ca2", "ca3", "ca4", "ca5", "ca6", "ca7",
    "ca8", "ca9", "ca10", "ca11", "cadc", "cafc",
)

CL_TYPE_RANK = {"020lead": 0, "015unanimous": 1, "010combined": 2}
CL_SCOTUS_RANK = {
    "010combined": 0,
    "020lead": 1,
    "025plurality": 2,
    "030concurrence": 3,
    "035concurrenceinpart": 4,
    "040dissent": 5,
}

SEP_HEADER_RE = re.compile(
    r"(?m)^\s*(?:[A-Z][A-Za-z'.\- ]{1,40},\s*(?:Chief\s+|Senior\s+)?(?:Circuit\s+)?Judge,\s*"
    r"(?:concurring|dissenting|dubitante)\b|(?:CONCURRING|DISSENTING)\s+OPINION\b)"
)

MARKS_RE = re.compile(
    r"\b430\s*U\.?\s*S\.?,?\s*(?:188|at\s+19[34])\b|\bMarks\s+v\.?\s+U(?:nited|\.)"
)
DIVIDED_RE = re.compile(
    r"\b(?:narrow\w*|fragment\w*|splinter\w*|fractur\w*|pluralit\w*)\b", re.I
)

US_START_RE = re.compile(
    r"(?<!\bat\s)\b(\d{1,3})\s+U\.?\s*S\.?\s+(?!at\b|C\.|S\.G\.|App\.)(\d{1,4})\b"
)
SCT_START_RE = re.compile(
    r"(?<!\bat\s)\b(\d{2,3})\s+S\.?\s*Ct\.?\s+(?!at\b)(\d{1,4})\b"
)

F2D_CITE_RE = re.compile(r"\b(\d{1,4})\s+F\.?\s*2d\s+(\d{1,5})\b")
F3D_CITE_RE = re.compile(r"\b(\d{1,4})\s+F\.?\s*3d\s+(\d{1,5})\b")

H6_ANNOUNCED_RE = re.compile(r"\bannounced\s+the\s+judgments?\s+of\s+the\s+Court\b", re.I)
H6_DELIVERED_RE = re.compile(
    r"\bdelivered\s+the\s+opinions?\s+of\s+the\s+Court\b|\bopinion\s+of\s+the\s+Court\s+(?:except|as\s+to|with\s+respect\s+to)\b",
    re.I,
)
WS_RE = re.compile(r"\s+")

BOOTSTRAP_B = 10_000
BOOTSTRAP_SEED = 20261224


def pct_type7(sorted_vals: list[float], p: float) -> float:
    n = len(sorted_vals)
    if n == 0:
        return 0.0
    idx = p * (n - 1)
    lo = int(idx)
    hi = min(lo + 1, n - 1)
    return sorted_vals[lo] + (idx - lo) * (sorted_vals[hi] - sorted_vals[lo])


def truncate_lead_text(text: str) -> str:
    if len(text) <= 500:
        return text
    m = SEP_HEADER_RE.search(text, pos=500)
    return text[: m.start()] if m else text


def marks_match_spans(text: str) -> list[tuple[int, int]]:
    return [m.span() for m in MARKS_RE.finditer(text)]


def is_marks_discussion(text: str, spans: list[tuple[int, int]]) -> bool:
    n = len(text)
    for s, e in spans:
        lo = max(0, s - 1500)
        hi = min(n, e + 1500)
        if DIVIDED_RE.search(text, lo, hi):
            return True
    return False


def extract_window_keys(
    text: str,
    spans: list[tuple[int, int]],
    window: int | None,
) -> set[tuple[str, int, int]]:
    """Extract all starting-page (reporter, vol, page) keys in merged +/-window around MARKS_RE spans."""
    keys: set[tuple[str, int, int]] = set()
    if window is None:
        regions = [(0, len(text))]
    else:
        n = len(text)
        raw = sorted((max(0, s - window), min(n, e + window)) for s, e in spans)
        regions = []
        for lo, hi in raw:
            if regions and lo <= regions[-1][1]:
                regions[-1] = (regions[-1][0], max(regions[-1][1], hi))
            else:
                regions.append((lo, hi))
    for lo, hi in regions:
        chunk = text[lo:hi]
        for m in US_START_RE.finditer(chunk):
            k = ("US", int(m.group(1)), int(m.group(2)))
            if k not in MARKS_EXCLUDED_KEYS:
                keys.add(k)
        for m in SCT_START_RE.finditer(chunk):
            k = ("SCT", int(m.group(1)), int(m.group(2)))
            if k not in MARKS_EXCLUDED_KEYS:
                keys.add(k)
    return keys


def canonical_cap_cite(obj: dict[str, Any], series: str) -> str | None:
    pat = F2D_CITE_RE if series == "F.2d" else F3D_CITE_RE
    official_hit = None
    any_hit = None
    for c in obj.get("citations") or []:
        cite = str(c.get("cite", ""))
        m = pat.search(cite)
        if m:
            norm = f"{int(m.group(1))} {series} {int(m.group(2))}"
            if c.get("type") == "official":
                official_hit = norm
                break
            if any_hit is None:
                any_hit = norm
    return official_hit or any_hit


def extract_cap_appellate_marks(cache_dir: Path) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    """Scan all pinned CAP F.2d (540..999) and F.3d (1..935) zips per PROTOCOL.md §3.1."""
    audit: dict[str, Any] = {
        "f2d_zips_scanned": 0,
        "f3d_zips_scanned": 0,
        "total_json_records": 0,
        "skipped_date_out_of_range_among_raw_candidates": 0,
        "skipped_non_circuit_courts_among_raw_candidates": Counter(),
        "skipped_empty_opinions_among_raw_candidates": 0,
        "skipped_missing_canonical_cite": 0,
        "marks_regex_hits_before_divided": 0,
        "marks_discussion_records_pre_dedup": 0,
        "marks_discussion_duplicate_canonical_cites": [],
    }
    # Map canonical_cite -> (sort_key, record)
    best_by_cite: dict[str, tuple[tuple[int, int, str], dict[str, Any]]] = {}

    jobs = [
        ("F.2d", cache_dir / "cap-f2d", "f2d", 540, 999, "1977-03-01", "9999-12-31"),
        ("F.3d", cache_dir / "cap", "f3d", 1, 935, "1977-03-01", "2019-08-31"),
    ]

    for series, folder, prefix, lo_vol, hi_vol, min_date, max_date in jobs:
        for vol in range(lo_vol, hi_vol + 1):
            zp = folder / f"{prefix}-{vol}.zip"
            if series == "F.2d":
                audit["f2d_zips_scanned"] += 1
            else:
                audit["f3d_zips_scanned"] += 1
            with zipfile.ZipFile(zp) as zf:
                for member in zf.namelist():
                    if not member.endswith(".json") or member.startswith("__MACOSX") or member.endswith("Metadata.json"):
                        continue
                    audit["total_json_records"] += 1
                    raw = zf.read(member)
                    # Fast pre-filter before full JSON decode: must mention 430 or Marks
                    if b"Marks" not in raw and b"430" not in raw:
                        continue
                    obj = json.loads(raw)
                    if not isinstance(obj, dict):
                        continue
                    court_abbr = str((obj.get("court") or {}).get("name_abbreviation", "")).strip()
                    if court_abbr not in CAP_CIRCUITS:
                        audit["skipped_non_circuit_courts_among_raw_candidates"][court_abbr or "<empty>"] += 1
                        continue
                    dec_date = str(obj.get("decision_date", "")).strip()
                    if not dec_date or dec_date < min_date or dec_date > max_date:
                        audit["skipped_date_out_of_range_among_raw_candidates"] += 1
                        continue
                    opinions = (obj.get("casebody") or {}).get("opinions") or []
                    if not opinions:
                        audit["skipped_empty_opinions_among_raw_candidates"] += 1
                        continue
                    lead_op = None
                    has_maj = False
                    for op in opinions:
                        if op.get("type") == "majority":
                            lead_op = op
                            has_maj = True
                            break
                    if lead_op is None:
                        lead_op = opinions[0]
                    raw_text = str(lead_op.get("text") or "")
                    if not raw_text:
                        audit["skipped_empty_opinions_among_raw_candidates"] += 1
                        continue
                    lead_text = truncate_lead_text(raw_text)
                    spans = marks_match_spans(lead_text)
                    if not spans:
                        continue
                    audit["marks_regex_hits_before_divided"] += 1
                    if not is_marks_discussion(lead_text, spans):
                        continue
                    audit["marks_discussion_records_pre_dedup"] += 1
                    cite = canonical_cap_cite(obj, series)
                    if not cite:
                        audit["skipped_missing_canonical_cite"] += 1
                        continue
                    member_path = f"{prefix}-{vol}.zip/{member}"
                    sort_key = (-(1 if has_maj else 0), -len(lead_text), member_path)
                    rec = {
                        "cite": cite,
                        "series": series,
                        "court": court_abbr,
                        "decision_date": dec_date,
                        "member_path": member_path,
                        "has_majority_type": has_maj,
                        "lead_len": len(lead_text),
                        "keys_500": extract_window_keys(lead_text, spans, 500),
                        "keys_1000": extract_window_keys(lead_text, spans, 1000),
                        "keys_1500": extract_window_keys(lead_text, spans, 1500),
                        "keys_full": extract_window_keys(lead_text, spans, None),
                    }
                    if cite in best_by_cite:
                        prev_key, prev_rec = best_by_cite[cite]
                        audit["marks_discussion_duplicate_canonical_cites"].append(
                            {
                                "cite": cite,
                                "existing": prev_rec["member_path"],
                                "candidate": member_path,
                                "kept": member_path if sort_key < prev_key else prev_rec["member_path"],
                            }
                        )
                        if sort_key < prev_key:
                            best_by_cite[cite] = (sort_key, rec)
                    else:
                        best_by_cite[cite] = (sort_key, rec)

    audit["skipped_non_circuit_courts_among_raw_candidates"] = dict(
        sorted(audit["skipped_non_circuit_courts_among_raw_candidates"].items())
    )
    audit["total_skipped_non_circuit_among_raw_candidates"] = sum(
        audit["skipped_non_circuit_courts_among_raw_candidates"].values()
    )
    audit["n_marks_discussion_duplicate_canonical_cites"] = len(
        audit["marks_discussion_duplicate_canonical_cites"]
    )
    opinions_out = [rec for _, rec in sorted(best_by_cite.values(), key=lambda x: x[1]["cite"])]
    audit["dedup_cap_marks_opinions"] = len(opinions_out)
    audit["dedup_f2d_marks_opinions"] = sum(1 for r in opinions_out if r["series"] == "F.2d")
    audit["dedup_f3d_marks_opinions"] = sum(1 for r in opinions_out if r["series"] == "F.3d")
    return opinions_out, audit


def extract_courtlistener_appellate_marks(sqlite_path: Path) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    """Query CourtListener opinions.sqlite (table `opinion`) per PROTOCOL.md §3.1."""
    con = sqlite3.connect(sqlite_path)
    placeholders = ",".join("?" for _ in CL_CIRCUITS)
    sql = f"""
        SELECT cluster, id, type, court, day, text
        FROM opinion
        WHERE why LIKE '%marks%'
          AND court IN ({placeholders})
          AND day >= 19770301
          AND day <= 20260930
          AND type IN ('020lead', '015unanimous', '010combined')
    """
    best_by_cluster: dict[int, tuple[tuple[int, int, int], tuple[int, int, str, str, int, str]]] = {}
    raw_rows = 0
    for cluster, oid, otype, court, day, text in con.execute(sql, CL_CIRCUITS):
        raw_rows += 1
        txt = text or ""
        skey = (CL_TYPE_RANK[otype], -len(txt), int(oid))
        if cluster not in best_by_cluster or skey < best_by_cluster[cluster][0]:
            best_by_cluster[cluster] = (skey, (int(cluster), int(oid), otype, court, int(day), txt))
    con.close()

    opinions_out: list[dict[str, Any]] = []
    for _, (_, (cluster, oid, otype, court, day, txt)) in sorted(best_by_cluster.items()):
        lead_text = truncate_lead_text(txt) if otype == "010combined" else txt
        spans = marks_match_spans(lead_text)
        if not spans or not is_marks_discussion(lead_text, spans):
            continue
        opinions_out.append(
            {
                "cite": f"CL:{cluster}",
                "cluster": cluster,
                "id": oid,
                "type": otype,
                "court": court,
                "day": day,
                "post_cap": day >= 20190901,
                "keys_500": extract_window_keys(lead_text, spans, 500),
                "keys_1000": extract_window_keys(lead_text, spans, 1000),
                "keys_1500": extract_window_keys(lead_text, spans, 1500),
                "keys_full": extract_window_keys(lead_text, spans, None),
            }
        )

    cl_audit = {
        "raw_query_rows": raw_rows,
        "dedup_clusters": len(best_by_cluster),
        "marks_discussion_full_1977_2026": len(opinions_out),
        "marks_discussion_post_cap_20190901_20260930": sum(1 for r in opinions_out if r["post_cap"]),
    }
    return opinions_out, cl_audit


def build_cap_us_index_and_h6_screen(
    cache_dir: Path,
    case_rows: list[dict[str, str]],
    v_primary_ids: set[str],
    nonunique_keys: set[tuple[str, int, int]],
) -> tuple[dict[str, Any], dict[str, dict[str, Any]]]:
    """Deterministic CAP U.S. Reports (us-329..572.zip) selector + H6 screen per PROTOCOL.md §3.3."""
    # Map target us_key -> list of SCDB rows eligible by decisionType in {1,6,7} and vol 329..572
    scdb_by_us_key: dict[tuple[str, int, int], dict[str, str]] = {}
    skipped_nonunique_us = 0
    for row in case_rows:
        dt = row.get("decisionType", "").strip()
        if dt not in {"1", "6", "7"}:
            continue
        k = norm_us_key(row.get("usCite"))
        if k is None:
            continue
        _, vol, page = k
        if not (329 <= vol <= 572):
            continue
        if k in MARKS_EXCLUDED_KEYS:
            continue
        if k in nonunique_keys:
            skipped_nonunique_us += 1
            continue
        scdb_by_us_key[k] = row

    vols_needed = sorted({k[1] for k in scdb_by_us_key})
    # For each key, keep best CAP record > 3000 chars by (-(1 if has_official else 0), -len, member_path)
    best_cap: dict[tuple[str, int, int], tuple[tuple[int, int, str], dict[str, Any]]] = {}
    multi_record_keys: list[dict[str, Any]] = []
    stub_discarded = 0

    for vol in vols_needed:
        zp = cache_dir / "cap" / f"us-{vol}.zip"
        with zipfile.ZipFile(zp) as zf:
            for member in zf.namelist():
                if not member.endswith(".json") or member.startswith("__MACOSX") or member.endswith("Metadata.json"):
                    continue
                obj = json.loads(zf.read(member))
                if not isinstance(obj, dict):
                    continue
                cites = obj.get("citations") or []
                matched_keys: list[tuple[tuple[str, int, int], bool]] = []
                for c in cites:
                    k = norm_us_key(str(c.get("cite", "")))
                    if k is not None and k in scdb_by_us_key:
                        matched_keys.append((k, c.get("type") == "official"))
                if not matched_keys:
                    continue
                # Deduplicate matched_keys for this record, preserving has_official = any(...)
                by_k: dict[tuple[str, int, int], bool] = {}
                for k, is_off in matched_keys:
                    by_k[k] = by_k.get(k, False) or is_off

                cb = obj.get("casebody") or {}
                parts = [str(cb.get("head_matter") or "")]
                for op in cb.get("opinions") or []:
                    parts.append(str(op.get("text") or ""))
                concat_text = WS_RE.sub(" ", " ".join(parts)).strip()
                if len(concat_text) <= 3000:
                    stub_discarded += 1
                    continue
                member_path = f"us-{vol}.zip/{member}"
                first8k = concat_text[:8000]
                for k, is_off in by_k.items():
                    skey = (-(1 if is_off else 0), -len(concat_text), member_path)
                    rec = {
                        "us_key": k,
                        "member_path": member_path,
                        "has_official": is_off,
                        "text_len": len(concat_text),
                        "first8k": first8k,
                        "head_matter": str(cb.get("head_matter") or ""),
                        "opinion_headers": [
                            {
                                "type": op.get("type"),
                                "author": op.get("author"),
                                "lead_snippet": str(op.get("text") or "")[:600],
                            }
                            for op in (cb.get("opinions") or [])
                        ],
                    }
                    if k in best_cap:
                        prev_skey, prev_rec = best_cap[k]
                        multi_record_keys.append(
                            {
                                "us_key": f"{k[1]} U.S. {k[2]}",
                                "existing": prev_rec["member_path"],
                                "candidate": member_path,
                                "kept": member_path if skey < prev_skey else prev_rec["member_path"],
                            }
                        )
                        if skey < prev_skey:
                            best_cap[k] = (skey, rec)
                    else:
                        best_cap[k] = (skey, rec)

    u_h6: dict[str, dict[str, Any]] = {}
    g_whole: set[str] = set()
    g_part_screen: set[str] = set()
    cap_us_by_cid: dict[str, dict[str, Any]] = {}

    for k, (_, cap_rec) in sorted(best_cap.items()):
        row = scdb_by_us_key[k]
        cid = row["caseId"].strip()
        dt = row["decisionType"].strip()
        first8k = cap_rec["first8k"]
        cap_us_by_cid[cid] = cap_rec
        screen_pos = False
        group = "NEG"
        if dt == "7":
            if cid in v_primary_ids:
                group = "G_whole"
                g_whole.add(cid)
        elif dt in {"1", "6"}:
            if H6_ANNOUNCED_RE.search(first8k) and H6_DELIVERED_RE.search(first8k):
                screen_pos = True
                group = "G_part_screen"
                g_part_screen.add(cid)
        u_h6[cid] = {
            "caseId": cid,
            "decisionType": dt,
            "usCite": row.get("usCite", "").strip(),
            "sctCite": row.get("sctCite", "").strip(),
            "caseName": row.get("caseName", "").strip(),
            "term": row.get("term", "").strip(),
            "group": group,
            "screen_pos": screen_pos,
            "member_path": cap_rec["member_path"],
            "text_len": cap_rec["text_len"],
        }

    h6_screen_summary = {
        "skipped_nonunique_us_keys_in_329_572": skipped_nonunique_us,
        "stub_records_discarded_le_3000": stub_discarded,
        "n_multi_record_us_keys": len(multi_record_keys),
        "multi_record_us_keys_sample": multi_record_keys[:25],
        "n_U_H6": len(u_h6),
        "n_G_whole": len(g_whole),
        "n_G_part_screen": len(g_part_screen),
        "n_L_H6_primary": len(g_whole | g_part_screen),
        "n_L_H6_audit_neg": len(u_h6) - len(g_whole | g_part_screen),
        "u_h6_records": u_h6,
        "g_whole_ids": sorted(g_whole),
        "g_part_screen_ids": sorted(g_part_screen),
    }
    return h6_screen_summary, cap_us_by_cid


def link_opinions_to_universe(
    opinions: list[dict[str, Any]],
    window_field: str,
    unique_key_map: dict[tuple[str, int, int], str],
    target_ids: set[str],
    nonunique_keys: set[tuple[str, int, int]],
    single_match_only: bool = False,
) -> dict[str, Any]:
    """Map appellate opinions to target universe with parallel collapsing and 1/m weighting."""
    lead_weights: dict[str, float] = defaultdict(float)
    lead_frac_weights: dict[str, Fraction] = defaultdict(Fraction)
    lead_unweighted_hits: dict[str, int] = defaultdict(int)
    matched_ops: list[tuple[str, list[str]]] = []
    suppressed_nonunique_hits = 0
    total_multi_match_ops = 0

    for op in opinions:
        keys: set[tuple[str, int, int]] = op[window_field]
        matched_cids: set[str] = set()
        for k in keys:
            if k in nonunique_keys:
                suppressed_nonunique_hits += 1
                continue
            cid = unique_key_map.get(k)
            if cid is not None and cid in target_ids:
                matched_cids.add(cid)
        if not matched_cids:
            continue
        m = len(matched_cids)
        if m > 1:
            total_multi_match_ops += 1
        if single_match_only and m != 1:
            continue
        cids_sorted = sorted(matched_cids)
        matched_ops.append((op["cite"], cids_sorted))
        w_f = 1.0 / m
        w_frac = Fraction(1, m)
        for cid in cids_sorted:
            lead_weights[cid] += w_f
            lead_frac_weights[cid] += w_frac
            lead_unweighted_hits[cid] += 1

    return {
        "n_matched_opinions": len(matched_ops),
        "n_multi_match_opinions_before_filter": total_multi_match_ops,
        "n_distinct_leads": len(lead_weights),
        "suppressed_nonunique_key_hits": suppressed_nonunique_hits,
        "lead_weights": dict(lead_weights),
        "lead_frac_weights": dict(lead_frac_weights),
        "lead_unweighted_hits": dict(lead_unweighted_hits),
        "matched_ops": matched_ops,
    }


def cluster_bootstrap_proportion(
    leads: list[tuple[str, float, bool]],
    b_reps: int = BOOTSTRAP_B,
    seed: int = BOOTSTRAP_SEED,
) -> dict[str, float]:
    """Exact PROTOCOL.md §5 lead-decision cluster bootstrap (Type-7 percentile)."""
    k = len(leads)
    if k == 0:
        return {"point": 0.0, "lo": 0.0, "hi": 0.0}
    tot_w = sum(w for _, w, _ in leads)
    point = sum(w for _, w, ind in leads if ind) / tot_w if tot_w > 0 else 0.0
    rng = random.Random(seed)
    reps: list[float] = []
    for _ in range(b_reps):
        num = 0.0
        den = 0.0
        for _ in range(k):
            _, w, ind = leads[rng.randrange(k)]
            den += w
            if ind:
                num += w
        reps.append(num / den if den > 0 else 0.0)
    reps.sort()
    return {"point": point, "lo": pct_type7(reps, 0.025), "hi": pct_type7(reps, 0.975)}


def opinion_bootstrap_proportion(
    matched_ops: list[tuple[str, list[str]]],
    indicator_ids: set[str],
    b_reps: int = BOOTSTRAP_B,
    seed: int = BOOTSTRAP_SEED,
) -> dict[str, float]:
    """Secondary opinion-level bootstrap sensitivity (PROTOCOL.md §5.3)."""
    ops_sorted = sorted(matched_ops, key=lambda x: x[0])
    m_ops = len(ops_sorted)
    if m_ops == 0:
        return {"point": 0.0, "lo": 0.0, "hi": 0.0}
    # Precompute each opinion's contribution (fraction of matched targets in indicator_ids)
    op_shares = [
        sum(1 for cid in cids if cid in indicator_ids) / len(cids)
        for _, cids in ops_sorted
    ]
    point = sum(op_shares) / m_ops
    rng = random.Random(seed)
    reps: list[float] = []
    for _ in range(b_reps):
        s = 0.0
        for _ in range(m_ops):
            s += op_shares[rng.randrange(m_ops)]
        reps.append(s / m_ops)
    reps.sort()
    return {"point": point, "lo": pct_type7(reps, 0.025), "hi": pct_type7(reps, 0.975)}


def concentration_metrics_and_bootstrap(
    lead_weights: dict[str, float],
    b_reps: int = BOOTSTRAP_B,
    seed: int = BOOTSTRAP_SEED,
) -> dict[str, Any]:
    """Exact H3 finite-census Top-10 share & Gini + descriptive cluster-bootstrap CIs."""
    items = sorted(lead_weights.items(), key=lambda x: x[0])
    k = len(items)
    if k == 0:
        return {"K": 0, "top10": 0.0, "gini": 0.0}

    def calc_gini(ws: list[float]) -> float:
        tot = sum(ws)
        if tot <= 0:
            return 0.0
        ws_asc = sorted(ws)
        # Exact O(K log K) formula identical to sum(|a-b|)/(2*K*sum(ws))
        n = len(ws_asc)
        acc = sum((2 * i - n + 1) * w for i, w in enumerate(ws_asc))
        return acc / (n * tot)

    ws_desc = sorted((w for _, w in items), reverse=True)
    tot = sum(ws_desc)
    top10 = sum(ws_desc[:10]) / tot
    top5 = sum(ws_desc[:5]) / tot
    top20 = sum(ws_desc[:20]) / tot
    gini = calc_gini(ws_desc)

    rng = random.Random(seed)
    t10_reps: list[float] = []
    g_reps: list[float] = []
    for _ in range(b_reps):
        ws = [items[rng.randrange(k)][1] for _ in range(k)]
        ws_d = sorted(ws, reverse=True)
        s = sum(ws_d)
        t10_reps.append(sum(ws_d[:10]) / s if k >= 10 else 1.0)
        g_reps.append(calc_gini(ws_d))
    t10_reps.sort()
    g_reps.sort()

    return {
        "K": k,
        "total_weight": tot,
        "top5": top5,
        "top10": top10,
        "top20": top20,
        "gini": gini,
        "top10_boot_ci": [pct_type7(t10_reps, 0.025), pct_type7(t10_reps, 0.975)],
        "gini_boot_ci": [pct_type7(g_reps, 0.025), pct_type7(g_reps, 0.975)],
    }


def evaluate_h2_h3_for_frame(
    link_res: dict[str, Any],
    v_primary_by_id: dict[str, dict[str, Any]],
    run_bootstrap: bool = True,
) -> dict[str, Any]:
    lw = link_res["lead_weights"]
    tot_w = sum(lw.values())
    reg_w: dict[str, float] = Counter()
    sub_w: dict[str, float] = Counter()
    for cid, w in lw.items():
        rec = v_primary_by_id[cid]
        reg_w[rec["regime"]] += w
        sub_w[rec["sub_regime"]] += w

    ab_ids = {cid for cid, r in v_primary_by_id.items() if r["regime"] in ("A", "B")}
    abd2_ids = {cid for cid, r in v_primary_by_id.items() if r["sub_regime"] in ("A", "B", "D2")}
    c_ids = {cid for cid, r in v_primary_by_id.items() if r["regime"] == "C"}

    leads_ab = [(cid, lw[cid], cid in ab_ids) for cid in sorted(lw)]
    leads_abd2 = [(cid, lw[cid], cid in abd2_ids) for cid in sorted(lw)]
    leads_c = [(cid, lw[cid], cid in c_ids) for cid in sorted(lw)]

    p_ab = sum(w for _, w, ind in leads_ab if ind) / tot_w if tot_w > 0 else 0.0
    p_abd2 = sum(w for _, w, ind in leads_abd2 if ind) / tot_w if tot_w > 0 else 0.0
    p_c = sum(w for _, w, ind in leads_c if ind) / tot_w if tot_w > 0 else 0.0

    out: dict[str, Any] = {
        "n_matched_opinions": link_res["n_matched_opinions"],
        "n_distinct_leads": link_res["n_distinct_leads"],
        "n_multi_match_opinions_before_filter": link_res["n_multi_match_opinions_before_filter"],
        "suppressed_nonunique_key_hits": link_res["suppressed_nonunique_key_hits"],
        "regime_weights": {k: reg_w.get(k, 0.0) for k in ("A", "B", "C", "D")},
        "sub_regime_weights": {k: sub_w.get(k, 0.0) for k in ("A", "B", "C1", "C2", "D1", "D2")},
        "regime_shares": {k: (reg_w.get(k, 0.0) / tot_w if tot_w > 0 else 0.0) for k in ("A", "B", "C", "D")},
        "sub_regime_shares": {k: (sub_w.get(k, 0.0) / tot_w if tot_w > 0 else 0.0) for k in ("A", "B", "C1", "C2", "D1", "D2")},
        "share_AB": p_ab,
        "share_ABD2": p_abd2,
        "share_C": p_c,
    }

    if run_bootstrap:
        ab_cb = cluster_bootstrap_proportion(leads_ab)
        abd2_cb = cluster_bootstrap_proportion(leads_abd2)
        c_cb = cluster_bootstrap_proportion(leads_c)
        ab_ob = opinion_bootstrap_proportion(link_res["matched_ops"], ab_ids)
        c_ob = opinion_bootstrap_proportion(link_res["matched_ops"], c_ids)
        conc = concentration_metrics_and_bootstrap(lw)

        # Exact MECE H2 & H3 verdicts (DESIGN.md §5)
        support_ok = (link_res["n_matched_opinions"] >= 200) and (link_res["n_distinct_leads"] >= 10)
        if not support_ok:
            h2_verdict = "NotJudged"
            h3_verdict = "NotJudged"
        else:
            if p_ab >= 0.60 and ab_cb["lo"] > 0.50 and c_cb["hi"] < 0.30:
                h2_verdict = "Supported"
            elif ab_cb["hi"] <= 0.50 or c_cb["lo"] >= 0.30:
                h2_verdict = "Falsified"
            else:
                h2_verdict = "Inconclusive"

            if conc["top10"] > 0.40 and conc["gini"] > 0.70:
                h3_verdict = "Supported"
            else:
                h3_verdict = "Falsified"

        out.update(
            {
                "cluster_boot_AB": ab_cb,
                "cluster_boot_ABD2": abd2_cb,
                "cluster_boot_C": c_cb,
                "opinion_boot_AB": ab_ob,
                "opinion_boot_C": c_ob,
                "concentration": conc,
                "H2_verdict": h2_verdict,
                "H3_verdict": h3_verdict,
            }
        )
    return out


def evaluate_h5_exact(
    comb_data: dict[str, Any],
    v_primary: list[dict[str, Any]],
    primary_link: dict[str, Any],
) -> dict[str, Any]:
    """Exact Fraction H5 evaluation across U_all_5_9 (primary) and all sensitivities."""
    def weighted_metrics(
        table: dict[str, Any],
        case_weights_frac: dict[str, Fraction],
        v_by_id: dict[str, dict[str, Any]],
    ) -> dict[str, Any]:
        by_key = {r["key"]: r for r in table["rows"]}
        tot_w = Fraction(0)
        mean_bin_num = Fraction(0)
        mean_tri_num = Fraction(0)
        w_sub = Fraction(0)
        w_bin = Fraction(0)
        w_tri = Fraction(0)
        covered_w = Fraction(0)
        for cid, w in case_weights_frac.items():
            if w == 0:
                continue
            key = v_by_id[cid]["lineup_key"]
            if key not in by_key:
                continue
            row = by_key[key]
            tot_w += w
            covered_w += w
            r_bin = Fraction(row["binary_rate_num"], row["binary_rate_den"])
            r_tri = Fraction(row["tri_rate_num"], row["tri_rate_den"])
            mean_bin_num += w * r_bin
            mean_tri_num += w * r_tri
            w_sub += w * row["subset_defined"]
            w_bin += w * row["binary_conflicts"]
            w_tri += w * row["tri_divergences"]

        if tot_w == 0:
            return {"covered_weight": 0.0, "mean_bin_float": 0.0}
        mean_bin = mean_bin_num / tot_w
        mean_tri = mean_tri_num / tot_w
        ratio_bin = w_bin / w_sub if w_sub > 0 else Fraction(0)
        ratio_tri = w_tri / w_sub if w_sub > 0 else Fraction(0)
        return {
            "covered_weight_float": float(covered_w),
            "mean_binary": {"num": mean_bin.numerator, "den": mean_bin.denominator, "float": float(mean_bin)},
            "mean_tri": {"num": mean_tri.numerator, "den": mean_tri.denominator, "float": float(mean_tri)},
            "ratio_of_weighted_sums_binary": {"num": ratio_bin.numerator, "den": ratio_bin.denominator, "float": float(ratio_bin)},
            "ratio_of_weighted_sums_tri": {"num": ratio_tri.numerator, "den": ratio_tri.denominator, "float": float(ratio_tri)},
        }

    v_by_id = {r["caseId"]: r for r in v_primary}
    scdb_weights = {r["caseId"]: Fraction(1, 1) for r in v_primary}
    cite_weights = dict(primary_link["lead_frac_weights"])

    u_all = comb_data["U_all_5_9_far_v0"]
    unw_bin = Fraction(u_all["unweighted_mean_binary"]["num"], u_all["unweighted_mean_binary"]["den"])
    half_thresh = unw_bin / 2

    scdb_m = weighted_metrics(u_all, scdb_weights, v_by_id)
    cite_m = weighted_metrics(u_all, cite_weights, v_by_id)

    scdb_ok = len(v_primary) >= 20
    cite_ok = (primary_link["n_matched_opinions"] >= 200) and (primary_link["n_distinct_leads"] >= 10)

    c_scdb = Fraction(scdb_m["mean_binary"]["num"], scdb_m["mean_binary"]["den"]) if scdb_ok else None
    c_cite = Fraction(cite_m["mean_binary"]["num"], cite_m["mean_binary"]["den"]) if cite_ok else None

    h5_scdb_verdict = (
        "NotJudged"
        if not scdb_ok
        else ("Supported" if c_scdb <= half_thresh else "Falsified")  # type: ignore[operator]
    )
    h5_cite_verdict = (
        "NotJudged"
        if not cite_ok
        else ("Supported" if c_cite <= half_thresh else "Falsified")  # type: ignore[operator]
    )
    if h5_scdb_verdict == "NotJudged" or h5_cite_verdict == "NotJudged":
        h5_combined = "NotJudged"
    elif h5_scdb_verdict == "Supported" and h5_cite_verdict == "Supported":
        h5_combined = "Supported"
    else:
        h5_combined = "Falsified"

    # Sensitivities across nov0, U_9_all, U_55, and unconstrained
    sensitivities = {}
    for uname in ("U_all_5_9_far_nov0", "U_all_5_9_unconstrained_v0", "U_9_all_far_v0", "U_55_far_v0"):
        tbl = comb_data[uname]
        sensitivities[uname] = {
            "unweighted_mean_binary": tbl["unweighted_mean_binary"],
            "unweighted_mean_tri": tbl["unweighted_mean_tri"],
            "scdb_weighted": weighted_metrics(tbl, scdb_weights, v_by_id),
            "cite_weighted": weighted_metrics(tbl, cite_weights, v_by_id),
        }

    return {
        "primary_universe": "U_all_5_9_far_v0",
        "unweighted_mean_binary": u_all["unweighted_mean_binary"],
        "half_threshold_binary": u_all["half_threshold_binary"],
        "scdb_weighted": scdb_m,
        "cite_weighted": cite_m,
        "scdb_reduction_pct": (1.0 - float(c_scdb / unw_bin)) * 100.0 if c_scdb is not None else None,
        "cite_reduction_pct": (1.0 - float(c_cite / unw_bin)) * 100.0 if c_cite is not None else None,
        "H5_scdb_verdict": h5_scdb_verdict,
        "H5_cite_verdict": h5_cite_verdict,
        "H5_combined_verdict": h5_combined,
        "sensitivities": sensitivities,
    }


def scdb_date_to_day(date_str: str) -> int | None:
    s = (date_str or "").strip()
    if not s:
        return None
    parts = s.split("/")
    if len(parts) != 3:
        return None
    try:
        m, d, y = int(parts[0]), int(parts[1]), int(parts[2])
    except ValueError:
        return None
    return y * 10000 + m * 100 + d


def extract_top20_official_headers(
    v_primary: list[dict[str, Any]],
    lead_frac_weights: dict[str, Fraction],
    nonunique_keys: set[tuple[str, int, int]],
    cap_us_by_cid: dict[str, dict[str, Any]],
    sqlite_path: Path | None,
) -> dict[str, Any]:
    """Exact PROTOCOL.md §2.5 deterministic Top-A header retrieval using exact Fraction weights."""
    ranked = sorted(
        v_primary,
        key=lambda r: (-lead_frac_weights.get(r["caseId"], Fraction(0)), r["usCite"] or "~", r["caseId"]),
    )
    k = min(20, len(ranked))
    if k == 0:
        return {"k": 0, "A": 0, "entries": []}
    cutoff_frac = lead_frac_weights.get(ranked[k - 1]["caseId"], Fraction(0))
    selected = [r for i, r in enumerate(ranked) if i < k or lead_frac_weights.get(r["caseId"], Fraction(0)) == cutoff_frac]

    con = sqlite3.connect(sqlite_path) if sqlite_path is not None else None
    entries = []
    for rank_idx, rec in enumerate(selected, start=1):
        cid = rec["caseId"]
        us_k = norm_us_key(rec["usCite"])
        sct_k = norm_sct_key(rec["sctCite"])
        cap_eligible = (
            us_k is not None
            and 329 <= us_k[1] <= 572
            and us_k not in nonunique_keys
            and cid in cap_us_by_cid
        )
        source = "UNAVAILABLE"
        header_text = ""
        opinion_snippets: list[dict[str, Any]] = []
        lookup_note = ""

        if cap_eligible:
            cap_rec = cap_us_by_cid[cid]
            source = f"CAP:{cap_rec['member_path']}"
            header_text = cap_rec["first8k"]
            opinion_snippets = cap_rec["opinion_headers"]
        else:
            if con is None:
                raise ValueError(f"Header for {cid} needs the CourtListener archive")
            day = scdb_date_to_day(rec["dateDecision"])
            if day is None:
                lookup_note = "malformed_or_blank_dateDecision"
            else:
                rows = con.execute(
                    "SELECT cluster, id, type, author, text FROM opinion WHERE court = 'scotus' AND day = ?",
                    (day,),
                ).fetchall()
                by_cl: dict[int, list[tuple[int, str, str, str]]] = defaultdict(list)
                for cl, oid, otype, author, text in rows:
                    by_cl[int(cl)].append((int(oid), str(otype or ""), str(author or ""), str(text or "")))
                docket = rec["docket"].strip()
                docket_re = re.compile(rf"\bNos?\.?\s*[^.\n]{{0,40}}\b{re.escape(docket)}\b", re.I) if docket else None

                matched_clusters: list[tuple[int, str, list[dict[str, Any]]]] = []
                for cl, cl_rows in sorted(by_cl.items()):
                    cl_rows.sort(key=lambda x: (CL_SCOTUS_RANK.get(x[1], 9), x[0]))
                    concat = "\n\n".join(x[3] for x in cl_rows)
                    matched = False
                    if docket_re is not None and docket_re.search(concat):
                        matched = True
                    if not matched and us_k is not None and us_k not in nonunique_keys:
                        for m in US_START_RE.finditer(concat):
                            if ("US", int(m.group(1)), int(m.group(2))) == us_k:
                                matched = True
                                break
                    if not matched and sct_k is not None and sct_k not in nonunique_keys:
                        for m in SCT_START_RE.finditer(concat):
                            if ("SCT", int(m.group(1)), int(m.group(2))) == sct_k:
                                matched = True
                                break
                    if matched:
                        snips = [
                            {"id": oid, "type": otype, "author": author, "lead_snippet": txt[:600]}
                            for oid, otype, author, txt in cl_rows
                        ]
                        matched_clusters.append((cl, WS_RE.sub(" ", concat).strip()[:8000], snips))
                if len(matched_clusters) == 1:
                    cl, htxt, snips = matched_clusters[0]
                    source = f"CL:cluster:{cl}"
                    header_text = htxt
                    opinion_snippets = snips
                else:
                    lookup_note = f"cl_matched_clusters={len(matched_clusters)}_on_day={day}"

        entries.append(
            {
                "rank": rank_idx,
                "caseId": cid,
                "usCite": rec["usCite"],
                "sctCite": rec["sctCite"],
                "caseName": rec["caseName"],
                "term": rec["term"],
                "dateDecision": rec["dateDecision"],
                "docket": rec["docket"],
                "primary_cap_weight": float(lead_frac_weights.get(cid, Fraction(0))),
                "primary_cap_weight_exact": str(lead_frac_weights.get(cid, Fraction(0))),
                "P_primary_S": rec["S"],
                "P_primary_D": rec["D"],
                "P_primary_regime": rec["regime"],
                "P_primary_sub_regime": rec["sub_regime"],
                "header_source": source,
                "lookup_note": lookup_note,
                "header_excerpt": header_text[:3500],
                "opinion_snippets": opinion_snippets,
            }
        )
    if con is not None:
        con.close()
    return {"k": k, "A": len(entries), "cutoff_weight": float(cutoff_frac), "cutoff_weight_exact": str(cutoff_frac), "entries": entries}
