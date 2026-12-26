#!/usr/bin/env python3
"""Portable offline & external replay script for the anonymous replication archive.

Usage (mutually exclusive modes):
  python3 -B replay.py --no-external [--allow-skip-lean]
      Verifies SHA256SUMS, generic anonymity compliance, cold Lean 4.35.0 proofs,
      Python unit/fuzz tests, and raw-byte paper assets offline.
  python3 -B replay.py --external-dir <DIR> --scdb-only [--allow-skip-lean]
      Verifies both SCDB 2026 Release 01 archives, recomputes SCDB coalition census
      (all 3 partition variants, H1, H4, Wilson CIs), exact Fraction combinatorics
      (U_all_5_9, U_9_all, U_55), exact H5_scdb (binary & 3-valued rates, reduction %,
      and verdict), and PartialCertifier Tiers 1-2, asserting exact agreement with
      committed results/*.json before running offline archive checks.
  python3 -B replay.py --external-dir <DIR> --cap-only [--allow-skip-lean]
      Adds CAP, 52 source extracts, the CAP exclusion and the exploratory Table S10.
      Header labels are inputs. This mode needs no CourtListener database.
  python3 -B replay.py --external-dir <DIR> [--allow-skip-lean]
      Verifies SCDB, all 1,639 CAP zips, and CourtListener opinions.sqlite (accepting
      either exact file SHA-256 or deterministic canonical content SHA-256 produced by
      build_courtlistener_sqlite.py), recomputes the entire empirical pipeline (SCDB,
      exact combinatorics, CAP F.2d+F.3d+U.S., CourtListener full & post-CAP, H1-H6
      primary & sensitivity frames, Stopping Rule #3 top-22 & H6 validation header
      audits, exploratory Gregg/Memoirs boilerplate diagnostic, and certifier Tiers
      1-2), asserts exact agreement against committed results/*.json, and runs all
      offline archive checks.

Archived-only component:
  The segregated exploratory Tier 3 retrospective diagnostic
  (`results/certifier_eval.json["tier3_segregated_batch02_diagnostic"]`) analyzes a
  separate previously archived 60-case exploratory corpus kept outside primary
  confirmatory hypotheses H1-H6 and is not recomputed from external public archives.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import math
import pathlib
import random
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def assert_close_obj(got: object, exp: object, label: str, tol: float = 1e-12) -> None:
    if isinstance(exp, bool) or isinstance(got, bool):
        assert got is exp, f"{label}: {got!r} != {exp!r}"
        return
    if isinstance(exp, int) and isinstance(got, int):
        assert got == exp, f"{label}: {got} != {exp}"
        return
    if isinstance(exp, (int, float)) and isinstance(got, (int, float)):
        assert math.isclose(float(got), float(exp), rel_tol=tol, abs_tol=tol), f"{label}: {got} != {exp}"
        return
    if isinstance(exp, dict):
        assert isinstance(got, dict), f"{label}: expected dict, got {type(got)}"
        assert set(got.keys()) == set(exp.keys()), f"{label}: keys {sorted(got.keys())} != {sorted(exp.keys())}"
        for k in exp:
            assert_close_obj(got[k], exp[k], f"{label}.{k}", tol=tol)
        return
    if isinstance(exp, list):
        assert isinstance(got, list) and len(got) == len(exp), f"{label}: list len mismatch"
        for i, (g_item, e_item) in enumerate(zip(got, exp)):
            assert_close_obj(g_item, e_item, f"{label}[{i}]", tol=tol)
        return
    assert got == exp, f"{label}: {got!r} != {exp!r}"


def verify_external(ext_dir: pathlib.Path, scdb_only: bool = False, cap_only: bool = False) -> dict[str, pathlib.Path]:
    manifest_path = ROOT / "external_manifest.json"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    resolved: dict[str, pathlib.Path] = {}

    for key, meta in manifest["single_archives"].items():
        if (cap_only or scdb_only) and not key.startswith("SCDB_"):
            continue
        p = ext_dir / str(meta["cache_rel"])
        assert p.exists(), f"Missing external archive: {p}"
        if key == "courtlistener_opinions.sqlite":
            exact_match = (p.stat().st_size == int(meta["bytes"])) and (sha256_file(p) == meta["sha256"])
            if exact_match:
                print("Verified courtlistener_opinions.sqlite via exact file SHA-256.")
            else:
                import build_courtlistener_sqlite as bcl

                info = bcl.verify_sqlite_content(p, manifest_path)
                print(
                    f"Verified courtlistener_opinions.sqlite via canonical row-content SHA-256 "
                    f"(scotus={info['scotus_rows']}, app_marks={info['federal_appellate_marks_rows']})."
                )
        else:
            assert p.stat().st_size == int(meta["bytes"]), f"Size mismatch on {key}"
            got = sha256_file(p)
            assert got == meta["sha256"], f"SHA-256 mismatch on {key}: {got} != {meta['sha256']}"
        resolved[key] = p

    if scdb_only:
        print(f"Verified SCDB external archives ({len(resolved)} files).")
        return resolved

    cap_rows = (ROOT / "corpus_manifest.tsv").read_text(encoding="utf-8").splitlines()[1:]
    for line in cap_rows:
        _corpus, cache_rel, size_s, exp_sha = line.split("\t")
        p = ext_dir / cache_rel
        assert p.exists(), f"Missing CAP zip: {p}"
        assert p.stat().st_size == int(size_s), f"Size mismatch on {cache_rel}"
        assert sha256_file(p) == exp_sha, f"SHA-256 mismatch on {cache_rel}"
    print(f"Verified all external archives ({len(resolved)} single + {len(cap_rows)} CAP zips).")
    return resolved


def run_external_recomputation(ext_dir: pathlib.Path, scdb_only: bool = False, cap_only: bool = False) -> None:
    resolved = verify_external(ext_dir, scdb_only=scdb_only, cap_only=cap_only)
    sys.path.insert(0, str(ROOT / "src"))

    import appellate_citations as ac
    import audits_and_diagnostics as ad
    import certifier_eval as ce
    import combinatorics as comb_mod
    import scdb_census as scdb_mod

    exp_headline = json.loads((ROOT / "results" / "headline_summary.json").read_text(encoding="utf-8"))
    exp_comb = json.loads((ROOT / "results" / "combinatorics.json").read_text(encoding="utf-8"))
    exp_scdb = json.loads((ROOT / "results" / "scdb_census_summary.json").read_text(encoding="utf-8"))
    exp_app = json.loads((ROOT / "results" / "appellate_h2_h3_h5_h6.json").read_text(encoding="utf-8"))
    exp_cert = json.loads((ROOT / "results" / "certifier_eval.json").read_text(encoding="utf-8"))

    # 1. Exact Fraction combinatorics (full JSON comparison)
    comb = comb_mod.build_all_combinatorics()
    assert_close_obj(comb, exp_comb, "combinatorics.json")

    # 2. SCDB 2026 Release 01 reconstruction (all 3 partition variants, counts, Wilson CIs, H1 & H4 verdicts)
    scdb = scdb_mod.evaluate_scdb_census(
        resolved["SCDB_2026_01_caseCentered_Citation.csv.zip"],
        resolved["SCDB_2026_01_justiceCentered_Citation.csv.zip"],
    )
    assert_close_obj(scdb["summaries"], exp_scdb["summaries"], "scdb_census_summary.summaries")
    assert_close_obj(scdb["variant_shifts"], exp_scdb["variant_shifts"], "scdb_census_summary.variant_shifts")

    # 3. Exact H5_scdb evaluation (always verified in both --scdb-only and full mode)
    v_primary = scdb["V_primary"]
    v_by_id = {r["caseId"]: r for r in v_primary}
    empty_lnk = {"n_matched_opinions": 0, "n_distinct_leads": 0, "lead_frac_weights": {}}
    h5_scdb_only = ac.evaluate_h5_exact(comb, v_primary, empty_lnk)
    exp_h5 = exp_app["H5_exact"]
    assert_close_obj(h5_scdb_only["unweighted_mean_binary"], exp_h5["unweighted_mean_binary"], "H5.unweighted_mean_binary")
    assert_close_obj(h5_scdb_only["half_threshold_binary"], exp_h5["half_threshold_binary"], "H5.half_threshold_binary")
    assert_close_obj(h5_scdb_only["scdb_weighted"], exp_h5["scdb_weighted"], "H5.scdb_weighted")
    assert_close_obj(h5_scdb_only["scdb_reduction_pct"], exp_h5["scdb_reduction_pct"], "H5.scdb_reduction_pct")
    assert h5_scdb_only["H5_scdb_verdict"] == exp_h5["H5_scdb_verdict"] == exp_headline["verdicts"]["H5_scdb"]
    for u_key in exp_h5["sensitivities"]:
        assert_close_obj(
            h5_scdb_only["sensitivities"][u_key]["scdb_weighted"],
            exp_h5["sensitivities"][u_key]["scdb_weighted"],
            f"H5.sensitivities.{u_key}.scdb_weighted",
        )

    # 4. PartialCertifier Tiers 1 & 2 exact equality + deterministic v2 sensitivity verification
    t1 = ce.evaluate_tier1()
    t2 = ce.evaluate_tier2()
    assert t1 == exp_cert["tier1_synthetic_S01_S06"], "Tier 1 certifier mismatch"
    assert t2 == exp_cert["tier2_doctrinal_D01_D11_and_C01"], "Tier 2 certifier mismatch"
    import sensitivity_v2 as sv2_mod

    exp_sv2 = json.loads((ROOT / "results" / "sensitivity_v2.json").read_text(encoding="utf-8"))
    assert sv2_mod.build_sensitivity_v2(ROOT) == exp_sv2, "sensitivity_v2.json mismatch"

    p_sum = scdb["summaries"]["P_primary"]
    if scdb_only:
        print(
            f"External SCDB-only recomputation VERIFIED against committed results/*.json: "
            f"V_primary={p_sum['n_valid']}, H1={p_sum['H1_verdict']} (AB={p_sum['AB_wilson']['p']:.4f}), "
            f"H4={p_sum['H4_verdict']} (notA={p_sum['notA_wilson']['p']:.4f}), "
            f"H5_scdb={h5_scdb_only['H5_scdb_verdict']} ({h5_scdb_only['scdb_weighted']['mean_binary']['float']:.6f}, "
            f"-{h5_scdb_only['scdb_reduction_pct']:.2f}%), Tiers 1-2 exact match."
        )
        print(
            "NOTE: CAP/CourtListener appellate frames (H2, H3, H5_cite, H6, header audits) require --external-dir with --cap-only or all sources; "
            "segregated exploratory Tier 3 (`certifier_eval.json['tier3_segregated_batch02_diagnostic']`) is archived-only."
        )
        return

    # Full external mode: CAP F.2d + F.3d + CAP U.S. + CourtListener + all sensitivities + header audits + exploratory boilerplate
    exp_ext = json.loads((ROOT / "results" / "extraction_audit.json").read_text(encoding="utf-8"))
    exp_top20_audit = json.loads((ROOT / "results" / "top20_audit.json").read_text(encoding="utf-8"))
    exp_h6_audit = json.loads((ROOT / "results" / "h6_audit.json").read_text(encoding="utf-8"))
    exp_boiler = json.loads((ROOT / "results" / "exploratory_boilerplate_diagnostic.json").read_text(encoding="utf-8"))

    v_ids = set(v_by_id)
    unique_map = scdb["global_index"]["unique_map"]
    nonunique_set = {
        (p[0], int(p[1]), int(p[2]))
        for p in (k.split(":") for k in scdb["global_index"]["nonunique_keys"])
    }

    cap_ops, cap_audit = ac.extract_cap_appellate_marks(ext_dir)
    if not cap_only:
        cl_ops, cl_audit = ac.extract_courtlistener_appellate_marks(resolved["courtlistener_opinions.sqlite"])
    h6_screen, cap_us_by_cid = ac.build_cap_us_index_and_h6_screen(ext_dir, scdb["case_rows"], v_ids, nonunique_set)

    assert_close_obj(cap_audit, exp_ext["cap"], "extraction_audit.cap")
    if not cap_only:
        assert_close_obj(cl_audit, exp_ext["courtlistener"], "extraction_audit.courtlistener")
    got_cap_us_counts = {k: v for k, v in h6_screen.items() if k not in ("u_h6_records", "g_whole_ids", "g_part_screen_ids")}
    assert_close_obj(got_cap_us_counts, exp_ext["cap_us"], "extraction_audit.cap_us")

    # H2 & H3 primary CAP W_1500
    cap_w1500 = ac.link_opinions_to_universe(cap_ops, "keys_1500", unique_map, v_ids, nonunique_set, single_match_only=False)
    h2_h3_primary = ac.evaluate_h2_h3_for_frame(cap_w1500, v_by_id, run_bootstrap=True)
    assert_close_obj(h2_h3_primary, exp_app["H2_H3_primary_CAP_W1500"], "H2_H3_primary_CAP_W1500")

    # CAP window sensitivities
    for label, field, sm_only in (
        ("W_500", "keys_500", False),
        ("W_1000", "keys_1000", False),
        ("W_full", "keys_full", False),
        ("W_1500_m1_only", "keys_1500", True),
    ):
        lnk = ac.link_opinions_to_universe(cap_ops, field, unique_map, v_ids, nonunique_set, single_match_only=sm_only)
        res = ac.evaluate_h2_h3_for_frame(lnk, v_by_id, run_bootstrap=True)
        assert_close_obj(res, exp_app["H2_H3_CAP_sensitivities"][label], f"H2_H3_CAP_sensitivities.{label}")

    # SCDB partition sensitivities on CAP W_1500
    for vname in ("P_strict_author", "P_merge_silent_dissent"):
        v_map = {r["caseId"]: r for r in scdb["variant_valid"][vname]}
        lnk = ac.link_opinions_to_universe(cap_ops, "keys_1500", unique_map, set(v_map), nonunique_set, single_match_only=False)
        res = ac.evaluate_h2_h3_for_frame(lnk, v_map, run_bootstrap=True)
        assert_close_obj(res, exp_app["H2_H3_SCDB_partition_sensitivities"][vname], f"H2_H3_SCDB_partition_sensitivities.{vname}")

    if not cap_only:
        # CourtListener full & post-CAP frames
        cl_full_lnk = ac.link_opinions_to_universe(cl_ops, "keys_1500", unique_map, v_ids, nonunique_set, single_match_only=False)
        cl_post_ops = [op for op in cl_ops if op["post_cap"]]
        cl_post_lnk = ac.link_opinions_to_universe(cl_post_ops, "keys_1500", unique_map, v_ids, nonunique_set, single_match_only=False)
        assert_close_obj(
            ac.evaluate_h2_h3_for_frame(cl_full_lnk, v_by_id, run_bootstrap=True),
            exp_app["H2_H3_CourtListener"]["CL_full_1977_2026"],
            "H2_H3_CourtListener.CL_full_1977_2026",
        )
        assert_close_obj(
            ac.evaluate_h2_h3_for_frame(cl_post_lnk, v_by_id, run_bootstrap=True),
            exp_app["H2_H3_CourtListener"]["CL_post_CAP_20190901_20260930"],
            "H2_H3_CourtListener.CL_post_CAP_20190901_20260930",
        )


    # Full H5 exact rational comparison (SCDB arm, citation arm, combined verdict, all sensitivities)
    h5_full = ac.evaluate_h5_exact(comb, v_primary, cap_w1500)
    assert_close_obj(h5_full, exp_h5, "H5_exact")

    # H6 primary + sensitivities (counts, cluster CI, opinion bootstrap, verdict)
    g_whole_ids = set(h6_screen["g_whole_ids"])
    g_part_ids = set(h6_screen["g_part_screen_ids"])
    l_h6_primary = g_whole_ids | g_part_ids
    u_h6_recs = h6_screen["u_h6_records"]
    l_h6_audit_neg = set(u_h6_recs) - l_h6_primary

    h6_primary_lnk = ac.link_opinions_to_universe(cap_ops, "keys_1500", unique_map, l_h6_primary, nonunique_set, single_match_only=False)
    h6_lw = h6_primary_lnk["lead_weights"]
    h6_leads = [(cid, h6_lw[cid], cid in g_part_ids) for cid in sorted(h6_lw)]
    h6_cb = ac.cluster_bootstrap_proportion(h6_leads)
    h6_ob = ac.opinion_bootstrap_proportion(h6_primary_lnk["matched_ops"], g_part_ids)
    h6_support_ok = (h6_primary_lnk["n_matched_opinions"] >= 50) and (h6_primary_lnk["n_distinct_leads"] >= 10)
    h6_verdict = (
        "NotJudged" if not h6_support_ok
        else ("Supported" if h6_cb["lo"] > 0.15 else ("Falsified" if h6_cb["hi"] <= 0.15 else "Inconclusive"))
    )
    cited_part = [(cid, h6_lw[cid], u_h6_recs[cid]) for cid in g_part_ids if h6_lw.get(cid, 0.0) > 0.0]
    cited_part.sort(key=lambda x: (-x[1], x[2]["usCite"] or "~", x[0]))

    got_h6_primary = {
        "n_matched_opinions": h6_primary_lnk["n_matched_opinions"],
        "n_distinct_leads": h6_primary_lnk["n_distinct_leads"],
        "n_cited_G_whole": sum(1 for cid in g_whole_ids if h6_lw.get(cid, 0.0) > 0),
        "n_cited_G_part_screen": len(cited_part),
        "weight_G_whole": sum(h6_lw.get(cid, 0.0) for cid in g_whole_ids),
        "weight_G_part_screen": sum(h6_lw.get(cid, 0.0) for cid in g_part_ids),
        "cluster_boot": h6_cb,
        "opinion_boot": h6_ob,
        "H6_verdict": h6_verdict,
    }
    assert_close_obj(got_h6_primary, exp_app["H6"]["primary_W_1500"], "H6.primary_W_1500")

    for label, ops_src, field, sm_only in (
        ("CAP_W_500", cap_ops, "keys_500", False),
        ("CAP_W_1000", cap_ops, "keys_1000", False),
        ("CAP_W_full", cap_ops, "keys_full", False),
        ("CAP_W_1500_m1_only", cap_ops, "keys_1500", True),
        *([] if cap_only else [
            ("CL_full_1977_2026", cl_ops, "keys_1500", False),
            ("CL_post_CAP", cl_post_ops, "keys_1500", False),
        ]),
    ):
        lnk = ac.link_opinions_to_universe(ops_src, field, unique_map, l_h6_primary, nonunique_set, single_match_only=sm_only)
        lw_s = lnk["lead_weights"]
        leads_s = [(cid, lw_s[cid], cid in g_part_ids) for cid in sorted(lw_s)]
        got_s = {
            "n_matched_opinions": lnk["n_matched_opinions"],
            "n_distinct_leads": lnk["n_distinct_leads"],
            "cluster_boot": ac.cluster_bootstrap_proportion(leads_s),
        }
        assert_close_obj(got_s, exp_app["H6"]["sensitivities"][label], f"H6.sensitivities.{label}")

    # Official-header audits (Stopping Rule #3 top-22 + H6 precision/FN) and exploratory Gregg/Memoirs diagnostic
    top20_headers = ac.extract_top20_official_headers(
        v_primary,
        cap_w1500["lead_frac_weights"],
        nonunique_set,
        cap_us_by_cid,
        resolved.get("courtlistener_opinions.sqlite"),
    )
    top20_audit = ad.build_top20_audit_summary(top20_headers, cap_w1500["lead_weights"], v_by_id)
    assert_close_obj(top20_audit, exp_top20_audit, "top20_audit.json")

    top10_part_headers = [
        {
            "rank": rank_i,
            "caseId": cid,
            "usCite": rec["usCite"],
            "caseName": rec["caseName"],
            "term": rec["term"],
            "decisionType": rec["decisionType"],
            "h6_weight": w,
            "member_path": cap_us_by_cid[cid]["member_path"],
            "header_excerpt": cap_us_by_cid[cid]["first8k"][:3000],
        }
        for rank_i, (cid, w, rec) in enumerate(cited_part[:10], start=1)
    ]
    h6_neg_lnk = ac.link_opinions_to_universe(cap_ops, "keys_1500", unique_map, l_h6_audit_neg, nonunique_set, single_match_only=False)
    eligible_neg_ids = sorted(cid for cid, hits in h6_neg_lnk["lead_unweighted_hits"].items() if hits >= 1)
    rng_fn = random.Random(ac.BOOTSTRAP_SEED)
    fn_sample_ids = rng_fn.sample(eligible_neg_ids, min(20, len(eligible_neg_ids)))
    fn_sample_headers = [
        {
            "caseId": cid,
            "usCite": u_h6_recs[cid]["usCite"],
            "caseName": u_h6_recs[cid]["caseName"],
            "term": u_h6_recs[cid]["term"],
            "decisionType": u_h6_recs[cid]["decisionType"],
            "unweighted_w1500_hits": h6_neg_lnk["lead_unweighted_hits"][cid],
            "member_path": cap_us_by_cid[cid]["member_path"],
            "header_excerpt": cap_us_by_cid[cid]["first8k"][:3000],
        }
        for cid in fn_sample_ids
    ]
    h6_audit = ad.build_h6_audit_summary(top10_part_headers, fn_sample_headers, h6_cb["point"])
    assert_close_obj(h6_audit, exp_h6_audit, "h6_audit.json")

    for key,data in [("top20", top20_headers), ("h6_precision", top10_part_headers), ("h6_fn",fn_sample_headers)]:
        assert_close_obj(data, json.loads((ROOT / "results" / (key + "_headers_raw.json")).read_text()), key + " source extracts")
    print("Verified the 52 source extracts. Audit classifications are supplied inputs.")
    sys.path.insert(0, str(ROOT / "extensions"))
    import diagnostics
    diagnostics.run(ext_dir, scdb, cap_ops, cap_w1500, write=False)
    if cap_only:
        cap_diag = ad.build_exploratory_boilerplate_diagnostic(
            ext_dir, cap_ops, None, v_primary, unique_map, nonunique_set, comb)
        assert_close_obj(cap_diag, {k:v for k,v in exp_boiler.items() if not k.startswith('CourtListener')},
                         "CAP diagnostic and joint case exclusion")
        print(f"SCDB + CAP verified. Primary n={p_sum['n_valid']}, H1={p_sum['H1_verdict']}, "
              f"H4={p_sum['H4_verdict']}, CAP n={h2_h3_primary['n_matched_opinions']}, "
              f"K={h2_h3_primary['n_distinct_leads']}, H2={h2_h3_primary['H2_verdict']}, "
              f"H3={h2_h3_primary['H3_verdict']}, H5={h5_full['H5_combined_verdict']}, "
              f"H6={h6_verdict}. CourtListener and Tier 3 excluded.")
        return

    expl_boiler = ad.build_exploratory_boilerplate_diagnostic(
        ext_dir, cap_ops, cl_ops, v_primary, unique_map, nonunique_set, comb
    )
    assert_close_obj(expl_boiler, exp_boiler, "exploratory_boilerplate_diagnostic.json")

    print(
        f"FULL external recomputation VERIFIED against committed results/*.json: "
        f"V_primary={p_sum['n_valid']} (H1={p_sum['H1_verdict']}, H4={p_sum['H4_verdict']}), "
        f"CAP W_1500={h2_h3_primary['n_matched_opinions']} (K={h2_h3_primary['n_distinct_leads']}, "
        f"H2={h2_h3_primary['H2_verdict']}, H3={h2_h3_primary['H3_verdict']}), "
        f"CL full={cl_audit['marks_discussion_full_1977_2026']}, "
        f"H5=(scdb:{h5_full['H5_scdb_verdict']}, cite:{h5_full['H5_cite_verdict']}, combined:{h5_full['H5_combined_verdict']}), "
        f"H6={h6_verdict} ({h6_cb['point']:.4f} [{h6_cb['lo']:.4f},{h6_cb['hi']:.4f}]), "
        f"top-22 audit={top20_audit['discrepancies']}/{top20_headers['A']}, H6 audits=10/10 & 0/20, Tiers 1-2 exact match."
    )
    print(
        "NOTE: Segregated exploratory Tier 3 (`results/certifier_eval.json['tier3_segregated_batch02_diagnostic']`) "
        "is archived-only (separate previously archived 60-case corpus outside primary hypotheses H1-H6)."
    )


def main() -> int:
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--no-external", action="store_true", help="Run full offline verification without external downloads")
    mode.add_argument("--external-dir", type=pathlib.Path, help="Path containing downloaded SCDB, CAP, and CourtListener archives")
    parser.add_argument(
        "--scdb-only",
        action="store_true",
        help="With --external-dir, verify & recompute SCDB + combinatorics + H5_scdb + certifier Tiers 1-2 only",
    )
    parser.add_argument(
        "--allow-skip-lean",
        action="store_true",
        help="Forward --allow-skip-lean to check_archive.py if Lean 4.35.0 is unavailable",
    )
    parser.add_argument("--cap-only", action="store_true", help="Reconstruct SCDB and CAP without the CourtListener archive")
    args = parser.parse_args()
    if sys.version_info < (3, 11):
        parser.error("Use Python 3.11 or later.")
    if not __debug__:
        parser.error("Python assertions must be enabled")
    if args.cap_only and (args.scdb_only or args.external_dir is None):
        parser.error("--cap-only requires --external-dir and excludes --scdb-only")

    if args.scdb_only and args.external_dir is None:
        parser.error("--scdb-only requires --external-dir")

    if args.external_dir is not None:
        run_external_recomputation(args.external_dir, scdb_only=args.scdb_only, cap_only=args.cap_only)

    cmd = [sys.executable, "-B", str(ROOT / "check_archive.py")]
    if args.allow_skip_lean:
        cmd.append("--allow-skip-lean")
    res = subprocess.run(cmd, cwd=str(ROOT), check=False)
    return res.returncode


if __name__ == "__main__":
    raise SystemExit(main())
