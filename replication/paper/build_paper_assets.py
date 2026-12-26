#!/usr/bin/env python3
"""Deterministic generator for Stage 3 paper macros, vector TikZ/PGFPlots figures,
and technical-supplement tables from committed Stage 2 results/*.json artifacts.

Pure Python standard library only. Supports `--verify` to assert byte-for-byte
reproducibility against committed generated files in `paper/`.
"""

from __future__ import annotations

import argparse
import csv
import io
import json
import pathlib
import sys
from collections import Counter
from fractions import Fraction
from typing import Any

STUDY_DIR = pathlib.Path(__file__).resolve().parent.parent
RESULTS_DIR = STUDY_DIR / "results"
PAPER_DIR = STUDY_DIR / "paper"


def load_json(name: str) -> Any:
    return json.loads((RESULTS_DIR / name).read_text(encoding="utf-8"))


def tex_escape(s: str) -> str:
    rep = [
        ("\\", r"\textbackslash{}"),
        ("&", r"\&"),
        ("%", r"\%"),
        ("$", r"\$"),
        ("#", r"\#"),
        ("_", r"\_"),
        ("{", r"\{"),
        ("}", r"\}"),
        ("~", r"\textasciitilde{}"),
        ("^", r"\textasciicircum{}"),
    ]
    out = s
    for a, b in rep:
        out = out.replace(a, b)
    return out


def tex_code(s: str) -> str:
    return tex_escape(s).replace(r"\_", r"\_\allowbreak{}")


def pct1(x: float) -> str:
    return f"{100.0 * x:.1f}\\%"


def pct2(x: float) -> str:
    return f"{100.0 * x:.2f}\\%"


def num4(x: float) -> str:
    return f"{x:.4f}"


def num6(x: float) -> str:
    return f"{x:.6f}"


def fmt_ci2(d: dict[str, Any]) -> str:
    return f"[{100.0 * d['lo']:.2f}\\%, {100.0 * d['hi']:.2f}\\%]"


def fmt_ci1(d: dict[str, Any]) -> str:
    return f"[{100.0 * d['lo']:.1f}\\%, {100.0 * d['hi']:.1f}\\%]"


def short_case_name(raw: str) -> str:
    mapping = {
        "IN RE DISBARMENT OF ISSERMAN": "In re Disbarment of Isserman",
        "BURNS ET AL. v. WILSON, SECRETARY OF DEFENSE, ET AL.": "Burns v. Wilson",
        "FERGUSON v. MOORE-MCCORMACK LINES, INC.": "Ferguson v. Moore-McCormack Lines",
        "AMERICAN EXPORT LINES, INC. v. ALVEZ et al.": "American Export Lines v. Alvez",
        "SALLY L. CONKRIGHT, et al. v. PAUL J. FROMMERT et al.": "Conkright v. Frommert",
        "FREE ENTERPRISE FUND AND BECKSTEAD AND WATTS, LLP v. PUBLIC COMPANY ACCOUNTING OVERSIGHT BOARD et al.": "Free Enterprise Fund v. PCAOB",
        "JESNER v. ARAB BANK, PLC": "Jesner v. Arab Bank, PLC",
        "CURRIER v. VIRGINIA": "Currier v. Virginia",
        "MITCHELL v. WISCONSIN": "Mitchell v. Wisconsin",
        "RAMOS v. LOUISIANA": "Ramos v. Louisiana",
        "NESTLE USA v. DOE I": "Nestle USA v. Doe I",
        "WHOLE WOMAN'S HEALTH v. JACKSON": "Whole Woman's Health v. Jackson",
        "VIDAL v. ELSTER": "Vidal v. Elster",
        "STANLEY v. CITY OF SANFORD, FLORIDA": "Stanley v. City of Sanford",
    }
    return mapping.get(raw, raw.title())


def compute_top22_cap_decomposition(data: dict[str, Any]) -> dict[str, float]:
    """Exact stepwise decomposition of the Top-22 CAP W_1500 audit sensitivity
    using exact rational weights from top25_cited_V_primary and primary regime_weights."""
    app = data["appellate"]
    cap_p = app["H2_H3_primary_CAP_W1500"]
    top20 = data["top20"]
    top25_map = {r["caseId"]: Fraction(r["weight_exact"]) for r in app["top25_cited_V_primary"]}

    # Primary regime weights (exact denominators divide 12 for all 1/m <= 4 matches)
    rw = {
        reg: Fraction(val).limit_denominator(10_000)
        for reg, val in cap_p["regime_weights"].items()
    }
    tot = sum(rw.values())
    assert tot == Fraction(188, 1)

    # Step 1: exclude PARTIAL_MAJORITY (Bakke, Lockett)
    rw1 = dict(rw)
    for rec in top20["records"]:
        if rec["audit_status"] == "PARTIAL_MAJORITY":
            w = top25_map[rec["caseId"]]
            rw1[rec["P_primary_regime"]] -= w
    tot1 = sum(rw1.values())

    # Step 2: apply principal-dissent reallocation on OVERLAPPING_JOINDER
    rw2 = dict(rw1)
    for rec in top20["records"]:
        if rec["audit_status"] == "OVERLAPPING_JOINDER":
            w = top25_map[rec["caseId"]]
            rw2[rec["P_primary_regime"]] -= w
            rw2[rec["principal_dissent_regime"]] += w

    # Step 3: apply REGIME_MISMATCH correction (Alameda Books)
    rw3 = dict(rw2)
    for rec in top20["records"]:
        if rec["audit_status"] == "REGIME_MISMATCH":
            w = top25_map[rec["caseId"]]
            rw3[rec["P_primary_regime"]] -= w
            rw3[rec["principal_dissent_regime"]] += w

    s1_a, s1_b = float(rw1["A"] / tot1), float(rw1["B"] / tot1)
    s2_a, s2_b = float(rw2["A"] / tot1), float(rw2["B"] / tot1)
    s3_a, s3_b = float(rw3["A"] / tot1), float(rw3["B"] / tot1)
    s1_ab = float((rw1["A"] + rw1["B"]) / tot1)
    s3_ab = float((rw3["A"] + rw3["B"]) / tot1)

    exp = top20["audited_sensitivity_principal_dissent_CAP_W1500"]
    assert abs(float(tot1) - exp["total_weight_excl_2_partial_maj"]) < 1e-12
    assert abs(s3_a - exp["regime_shares"]["A"]) < 1e-12
    assert abs(s3_b - exp["regime_shares"]["B"]) < 1e-12
    assert abs(s3_ab - exp["share_AB"]) < 1e-12

    return {
        "tot1": float(tot1),
        "s1_a": s1_a,
        "s1_b": s1_b,
        "s1_ab": s1_ab,
        "s2_a": s2_a,
        "s2_b": s2_b,
        "s3_a": s3_a,
        "s3_b": s3_b,
        "s3_ab": s3_ab,
        "overlap_shift_pp": 100.0 * (s2_a - s1_a),
        "alameda_shift_pp": 100.0 * (s2_a - s3_a),
        "net_a_shift_pp": 100.0 * (s3_a - cap_p["regime_shares"]["A"]),
        "net_b_shift_pp": 100.0 * (cap_p["regime_shares"]["B"] - s3_b),
    }


def build_macros(data: dict[str, Any]) -> str:
    scdb = data["scdb"]["summaries"]
    p_prim = scdb["P_primary"]
    p_merge = scdb["P_merge_silent_dissent"]
    p_strict = scdb["P_strict_author"]
    shifts = data["scdb"]["variant_shifts"]
    scdb_audit = data["scdb_audit"]
    ext = data["extraction_audit"]
    app = data["appellate"]
    cap_p = app["H2_H3_primary_CAP_W1500"]
    cap_sens = app["H2_H3_CAP_sensitivities"]
    cl_full = app["H2_H3_CourtListener"]["CL_full_1977_2026"]
    cl_post = app["H2_H3_CourtListener"]["CL_post_CAP_20190901_20260930"]
    h5 = app["H5_exact"]
    h6 = app["H6"]
    expl = data["exploratory"]
    top20 = data["top20"]
    h6_aud = data["h6_audit"]
    lean = data["lean"]
    ce = data["certifier"]
    comb = data["combinatorics"]
    rows = data["v_primary_rows"]
    sv2 = data["sensitivity_v2"]
    sv2_reg = sv2["theorem_2b_finite_regression"]
    sv2_sr = sv2["same_regime_bloc_size_sensitivity"]
    sv2_sc = sv2_sr["scenarios"]
    sv2_cd = sv2["census_drivers"]
    sv2_gregg = next(c for c in sv2_sr["cases"] if c["caseId"] == "1975-173")

    total_audited_thms = sum(m["theorem_count"] for m in lean["modules"].values())
    distinct_lineups = len(set((r["N"], r["S"], r["D"]) for r in rows))
    top8_count = sum(
        c for _, c in Counter((r["N"], r["S"], r["D"]) for r in rows).most_common(8)
    )
    top8_share = top8_count / len(rows)
    fullilove_rate = next(
        float(cr["binary_rate_float"])
        for cr in comb["U_all_5_9_far_v0"]["rows"]
        if cr["N"] == 9 and cr["S"] == [3, 2, 1] and cr["D"] == [3]
    )
    unw_tri = float(comb["U_all_5_9_far_v0"]["unweighted_mean_tri"]["float"])
    scdb_tri = float(h5["scdb_weighted"]["mean_tri"]["float"])
    scdb_tri_red_pct = 100.0 * (unw_tri - scdb_tri) / unw_tri
    dec = compute_top22_cap_decomposition(data)
    s1_tot, s1_a, s1_b = dec["tot1"], dec["s1_a"], dec["s1_b"]
    s2_a, s2_b = dec["s2_a"], dec["s2_b"]
    s3_a, s3_b = dec["s3_a"], dec["s3_b"]
    overlap_shift_pp = dec["overlap_shift_pp"]
    alameda_shift_pp = dec["alameda_shift_pp"]
    net_a_shift_pp = dec["net_a_shift_pp"]
    net_b_shift_pp = dec["net_b_shift_pp"]

    macros: list[tuple[str, str]] = [
        # Lean counts
        ("LeanModuleCount", str(len(lean["modules"]))),
        ("LeanTheoremCount", str(total_audited_thms)),
        ("LeanTotalDeclCount", "185"),
        ("LeanMarksCoreCount", str(lean["modules"]["MarksCore.lean"]["theorem_count"])),
        ("LeanSpatialCount", str(lean["modules"]["SpatialSeparation.lean"]["theorem_count"])),
        ("LeanCertifierCount", str(lean["modules"]["PartialCertifier.lean"]["theorem_count"])),
        ("LeanCombinatoricsCount", str(lean["modules"]["CombinatoricsExact.lean"]["theorem_count"])),
        ("LeanEssentialReadsCount", str(lean["modules"]["EssentialReads.lean"]["theorem_count"])),
        ("LeanTableBoundaryCount", str(lean["modules"]["TableBoundary.lean"]["theorem_count"])),
        ("LeanPrototypeCount", str(lean["modules"]["MarksPrototype.lean"]["theorem_count"])),
        # SCDB census
        ("SCDBTotalCases", f"{scdb_audit['total_scdb_cases']:,}"),
        ("SCDBTotalDTSeven", str(scdb_audit["total_decisionType_7"])),
        ("SCDBAnomalyCount", str(len(data["anomalies"]))),
        ("SCDBNonPartExcluded", str(scdb_audit["non_participating_justice_rows_excluded"])),
        ("SCDBGlobalNonUniqueKeys", str(scdb_audit["global_nonunique_reporter_keys"])),
        ("SCDBGlobalUniqueKeys", f"{scdb_audit['global_unique_reporter_keys']:,}"),
        ("VPrimaryN", str(p_prim["n_valid"])),
        ("VPrimaryDistinctLineups", str(distinct_lineups)),
        ("VPrimaryTopEightCount", str(top8_count)),
        ("VPrimaryTopEightPct", pct1(top8_share)),
        ("FulliloveExactConflict", f"{fullilove_rate:.3f}"),
        ("VPrimaryOddN", str(p_prim["parity_counts"]["odd"])),
        ("VPrimaryEvenN", str(p_prim["parity_counts"]["even"])),
        ("VPrimaryNnine", str(p_prim["bench_size_counts"]["9"])),
        ("VPrimaryNeight", str(p_prim["bench_size_counts"]["8"])),
        ("VPrimaryNseven", str(p_prim["bench_size_counts"]["7"])),
        ("VPrimaryNsix", str(p_prim["bench_size_counts"]["6"])),
        ("VPrimaryRegA", str(p_prim["regime_counts"]["A"])),
        ("VPrimaryRegAPct", pct1(p_prim["regime_counts"]["A"] / p_prim["n_valid"])),
        ("VPrimaryRegB", str(p_prim["regime_counts"]["B"])),
        ("VPrimaryRegBPct", pct1(p_prim["regime_counts"]["B"] / p_prim["n_valid"])),
        ("VPrimaryRegC", str(p_prim["regime_counts"]["C"])),
        ("VPrimaryRegCPct", pct2(p_prim["C_wilson"]["p"])),
        ("VPrimaryRegCCI", fmt_ci2(p_prim["C_wilson"])),
        ("VPrimaryRegCOne", str(p_prim["sub_regime_counts"]["C1"])),
        ("VPrimaryRegCTwo", str(p_prim["sub_regime_counts"]["C2"])),
        ("VPrimaryRegD", str(p_prim["regime_counts"]["D"])),
        ("VPrimaryRegDPct", pct1(p_prim["regime_counts"]["D"] / p_prim["n_valid"])),
        ("VPrimaryRegDOne", str(p_prim["sub_regime_counts"]["D1"])),
        ("VPrimaryRegDTwo", str(p_prim["sub_regime_counts"]["D2"])),
        ("VPrimaryABK", str(p_prim["AB_wilson"]["k"])),
        ("VPrimaryABPct", pct2(p_prim["AB_wilson"]["p"])),
        ("VPrimaryABCI", fmt_ci2(p_prim["AB_wilson"])),
        ("VPrimaryABDTwoK", str(p_prim["ABD2_wilson"]["k"])),
        ("VPrimaryABDTwoPct", pct2(p_prim["ABD2_wilson"]["p"])),
        ("VPrimaryABDTwoCI", fmt_ci2(p_prim["ABD2_wilson"])),
        ("VPrimaryNotAK", str(p_prim["notA_wilson"]["k"])),
        ("VPrimaryNotAPct", pct2(p_prim["notA_wilson"]["p"])),
        ("VPrimaryNotACI", fmt_ci2(p_prim["notA_wilson"])),
        ("PMergeSameShared", str(shifts["P_merge_silent_dissent"]["same_regime_on_shared"])),
        ("PStrictValidN", str(p_strict["n_valid"])),
        ("PStrictSameShared", str(shifts["P_strict_author"]["same_regime_on_shared"])),
        ("PStrictABPct", pct2(p_strict["AB_wilson"]["p"])),
        ("PStrictCPct", pct2(p_strict["C_wilson"]["p"])),
        ("PStrictNotAPct", pct2(p_strict["notA_wilson"]["p"])),
        # H5 exact combinatorics
        ("HFiveUnwBin", num6(h5["unweighted_mean_binary"]["float"])),
        ("HFiveUnwTri", num6(unw_tri)),
        ("HFiveHalfBin", num6(h5["half_threshold_binary"]["float"])),
        ("HFiveSCDBBin", num6(h5["scdb_weighted"]["mean_binary"]["float"])),
        ("HFiveSCDBTri", num6(scdb_tri)),
        ("HFiveSCDBRedPct", f"{h5['scdb_reduction_pct']:.2f}\\%"),
        ("HFiveSCDBTriRedPct", f"{scdb_tri_red_pct:.2f}\\%"),
        ("HFiveCiteBin", num6(h5["cite_weighted"]["mean_binary"]["float"])),
        ("HFiveRatioSCDB", num4(h5["scdb_weighted"]["ratio_of_weighted_sums_binary"]["float"])),
        ("HFiveUnwUncon", num6(h5["sensitivities"]["U_all_5_9_unconstrained_v0"]["unweighted_mean_binary"]["float"])),
        ("HFiveSCDBUncon", num6(h5["sensitivities"]["U_all_5_9_unconstrained_v0"]["scdb_weighted"]["mean_binary"]["float"])),
        ("HFiveUFiveFiveSpaces", f"{comb['U_55_far_v0']['sum_total_spaces']:,}"),
        ("HFiveUFiveFiveSub", f"{comb['U_55_far_v0']['sum_subset_defined']:,}"),
        ("HFiveUFiveFiveConf", f"{comb['U_55_far_v0']['sum_binary_conflicts']:,}"),
        # CAP & CourtListener extraction
        ("CAPTotalRecords", f"{ext['cap']['total_json_records']:,}"),
        ("CAPMarksOps", str(ext["cap"]["dedup_cap_marks_opinions"])),
        ("CAPFTwoDOps", str(ext["cap"]["dedup_f2d_marks_opinions"])),
        ("CAPFThreeDOps", str(ext["cap"]["dedup_f3d_marks_opinions"])),
        ("CAPSkippedNonCir", str(ext["cap"]["total_skipped_non_circuit_among_raw_candidates"])),
        ("CLMarksFull", str(ext["courtlistener"]["marks_discussion_full_1977_2026"])),
        ("CLMarksPostCAP", str(ext["courtlistener"]["marks_discussion_post_cap_20190901_20260930"])),
        # Primary CAP W1500
        ("CAPPrimMatched", str(cap_p["n_matched_opinions"])),
        ("CAPPrimLeads", str(cap_p["n_distinct_leads"])),
        ("CAPPrimAPct", pct1(cap_p["regime_shares"]["A"])),
        ("CAPPrimBPct", pct1(cap_p["regime_shares"]["B"])),
        ("CAPPrimABPct", pct2(cap_p["share_AB"])),
        ("CAPPrimABCI", fmt_ci2(cap_p["cluster_boot_AB"])),
        ("CAPPrimCPct", pct2(cap_p["share_C"])),
        ("CAPPrimCCI", fmt_ci2(cap_p["cluster_boot_C"])),
        ("CAPPrimDPct", pct1(cap_p["regime_shares"]["D"])),
        ("CAPPrimTopTen", pct2(cap_p["concentration"]["top10"])),
        ("CAPPrimGini", num4(cap_p["concentration"]["gini"])),
        # Secondary CL full & CAP Wfull
        ("CLFullMatched", str(cl_full["n_matched_opinions"])),
        ("CLFullLeads", str(cl_full["n_distinct_leads"])),
        ("CLFullABPct", pct1(cl_full["share_AB"])),
        ("CLFullCPct", pct1(cl_full["share_C"])),
        ("CLFullTopTen", pct1(cl_full["concentration"]["top10"])),
        ("CLFullGini", num4(cl_full["concentration"]["gini"])),
        ("CAPWFullMatched", str(cap_sens["W_full"]["n_matched_opinions"])),
        ("CAPWFullLeads", str(cap_sens["W_full"]["n_distinct_leads"])),
        ("CAPWFullABPct", pct1(cap_sens["W_full"]["share_AB"])),
        ("CAPWFullCPct", pct1(cap_sens["W_full"]["share_C"])),
        ("CAPWFiveHundredCPct", pct1(cap_sens["W_500"]["share_C"])),
        ("CAPWThousandCPct", pct1(cap_sens["W_1000"]["share_C"])),
        ("CLPostMatched", str(cl_post["n_matched_opinions"])),
        # Exploratory Gregg / Memoirs diagnostic
        ("ExplGreggHits", str(expl["direct_gregg_169n15_proof"]["cap_w1500_gregg_hits"])),
        ("ExplGreggPinpoint", str(expl["direct_gregg_169n15_proof"]["verbatim_169_n15_count"])),
        ("ExplGreggPinpointPct", pct1(expl["direct_gregg_169n15_proof"]["verbatim_169_n15_share"])),
        ("ExplGreggShare", pct2(app["top25_cited_V_primary"][0]["share"])),
        ("ExplMemoirsShare", pct2(app["top25_cited_V_primary"][4]["share"])),
        ("ExplCombinedGMShare", pct2(app["top25_cited_V_primary"][0]["share"] + app["top25_cited_V_primary"][4]["share"])),
        ("ExplCAPN", str(expl["CAP_W1500_excl_Gregg_Memoirs"]["n_matched_opinions"])),
        ("ExplCAPABPct", pct2(expl["CAP_W1500_excl_Gregg_Memoirs"]["share_AB"])),
        ("ExplCAPABCI", fmt_ci1(expl["CAP_W1500_excl_Gregg_Memoirs"]["cluster_boot_AB"])),
        ("ExplCAPCPct", pct2(expl["CAP_W1500_excl_Gregg_Memoirs"]["share_C"])),
        ("ExplCAPHFive", num6(expl["CAP_W1500_excl_Gregg_Memoirs"]["H5_cite_binary_float"])),
        ("ExplCAPHFiveRed", f"{expl['CAP_W1500_excl_Gregg_Memoirs']['H5_cite_reduction_pct']:.1f}\\%"),
        ("ExplCLN", str(expl["CourtListener_full_excl_Gregg_Memoirs"]["n_matched_opinions"])),
        ("ExplCLABPct", pct2(expl["CourtListener_full_excl_Gregg_Memoirs"]["share_AB"])),
        ("ExplCLCPct", pct2(expl["CourtListener_full_excl_Gregg_Memoirs"]["share_C"])),
        ("ExplCLHFive", num6(expl["CourtListener_full_excl_Gregg_Memoirs"]["H5_cite_binary_float"])),
        ("ExplCLHFiveRed", f"{expl['CourtListener_full_excl_Gregg_Memoirs']['H5_cite_reduction_pct']:.1f}\\%"),
        # Top-22 audit
        ("TopAuditA", str(top20["A"])),
        ("TopAuditDisc", str(top20["discrepancies"])),
        ("TopAuditDiscPct", pct2(top20["discrepancy_rate"])),
        ("TopAuditMatch", str(top20["status_breakdown"]["MATCH"])),
        ("TopAuditOverlap", str(top20["status_breakdown"]["OVERLAPPING_JOINDER"])),
        ("TopAuditPartMaj", str(top20["status_breakdown"]["PARTIAL_MAJORITY"])),
        ("TopAuditRegMis", str(top20["status_breakdown"]["REGIME_MISMATCH"])),
        ("TopAuditSensSCDBAB", pct2(top20["audited_sensitivity_principal_dissent_SCDB"]["share_AB"])),
        ("TopAuditSensSCDBNotA", pct2(top20["audited_sensitivity_principal_dissent_SCDB"]["share_notA"])),
        ("TopAuditSensCAPAB", pct2(top20["audited_sensitivity_principal_dissent_CAP_W1500"]["share_AB"])),
        ("TopAuditSensCAPA", pct2(s3_a)),
        ("TopAuditSensCAPB", pct2(s3_b)),
        ("TopAuditCapExclTot", f"{s1_tot:.2f}"),
        ("TopAuditCapExclA", pct2(s1_a)),
        ("TopAuditCapExclB", pct2(s1_b)),
        ("TopAuditCapOverlapA", pct2(s2_a)),
        ("TopAuditCapOverlapB", pct2(s2_b)),
        ("TopAuditCapOverlapShiftPP", f"{overlap_shift_pp:.2f}"),
        ("TopAuditCapAlamedaShiftPP", f"{alameda_shift_pp:.2f}"),
        ("TopAuditCapNetAShiftPP", f"{net_a_shift_pp:.2f}"),
        ("TopAuditCapNetBShiftPP", f"{net_b_shift_pp:.2f}"),
        # H6
        ("HSixUCount", f"{h6['screen_counts']['n_U_H6']:,}"),
        ("HSixGWhole", str(h6["screen_counts"]["n_G_whole"])),
        ("HSixGPart", str(h6["screen_counts"]["n_G_part_screen"])),
        ("HSixPrimMatched", str(h6["primary_W_1500"]["n_matched_opinions"])),
        ("HSixPrimLeads", str(h6["primary_W_1500"]["n_distinct_leads"])),
        ("HSixPrimShare", pct2(h6["primary_W_1500"]["cluster_boot"]["point"])),
        ("HSixPrimClusterCI", fmt_ci2(h6["primary_W_1500"]["cluster_boot"])),
        ("HSixPrimOpCI", fmt_ci2(h6["primary_W_1500"]["opinion_boot"])),
        ("HSixWFullShare", pct2(h6["sensitivities"]["CAP_W_full"]["cluster_boot"]["point"])),
        ("HSixWFullCI", fmt_ci2(h6["sensitivities"]["CAP_W_full"]["cluster_boot"])),
        ("HSixCLFullShare", pct2(h6["sensitivities"]["CL_full_1977_2026"]["cluster_boot"]["point"])),
        ("HSixPrecNum", str(h6_aud["precision_audit"]["true_positives"])),
        ("HSixPrecDen", str(h6_aud["precision_audit"]["n_audited"])),
        ("HSixFNNum", str(h6_aud["false_negative_audit"]["false_negatives"])),
        ("HSixFNDen", str(h6_aud["false_negative_audit"]["n_audited"])),
        ("HSixFNPool", str(h6["false_negative_audit_pool"]["n_screen_negative_with_ge1_w1500_hit"])),
        # Certifier Tier 1/2/3
        ("TierOneVariants", str(len(ce["tier1_synthetic_S01_S06"]))),
        ("TierThreeTotal", str(ce["tier3_segregated_batch02_diagnostic"]["total_cases"])),
        ("TierThreeSplits", str(ce["tier3_segregated_batch02_diagnostic"]["n_splits"])),
        ("TierThreeInVPrim", str(ce["tier3_segregated_batch02_diagnostic"]["n_splits_in_V_primary"])),
        # v2 regression, census drivers, and same-regime bloc-size sensitivity
        ("ThmTwoBTotalCombos", f"{sv2_reg['total_combinations']:,}"),
        ("ThmTwoBUnmodFails", f"{sv2_reg['unmodified_printed_failures']:,}"),
        ("CombRecountRows", str(sv2["combinatorics_890_crosscheck"]["total_rows_verified"])),
        ("VPrimaryZeroBinCount", str(sv2_cd["retained_zero_binary_conflict_count"])),
        ("VPrimaryZeroTriCount", str(sv2_cd["retained_zero_tri_divergence_count"])),
        ("MathCCount", str(sv2_cd["equal_mathematical_lineup_weight"]["count_in_C"])),
        ("MathCSharePct", pct2(sv2_cd["equal_mathematical_lineup_weight"]["share_in_C"]["float"])),
        ("MathCMeanPct", pct2(sv2_cd["equal_mathematical_lineup_weight"]["mean_binary_given_C"]["float"])),
        ("MathCMeanDec", num6(sv2_cd["equal_mathematical_lineup_weight"]["mean_binary_given_C"]["float"])),
        ("SCDBCCount", str(sv2_cd["equal_retained_record_weight"]["count_in_C"])),
        ("SCDBCMeanPct", pct2(sv2_cd["equal_retained_record_weight"]["mean_binary_given_C"]["float"])),
        ("SCDBCMeanDec", num6(sv2_cd["equal_retained_record_weight"]["mean_binary_given_C"]["float"])),
        ("TopAuditExactBlocMatch", str(sv2_sr["top22_exact_bloc_matches"])),
        ("TopAuditSameRegDiffBloc", str(sv2_sr["top22_same_regime_bloc_differences"])),
        ("SensGreggOldRatePct", pct2(sv2_gregg["old_binary_rate"]["float"])),
        ("SensGreggNewRatePct", pct2(sv2_gregg["new_binary_rate"]["float"])),
        ("SensGreggCapNumSharePct", pct2(sv2_gregg["share_of_frozen_cap_binary_numerator"]["float"])),
        ("SensVOneSCDBBinPct", f"{100.0 * sv2_sc['frozen_v1']['census_binary']['float']:.3f}\\%"),
        ("SensVOneSCDBTriPct", f"{100.0 * sv2_sc['frozen_v1']['census_tri']['float']:.3f}\\%"),
        ("SensVOneCAPBinPct", f"{100.0 * sv2_sc['frozen_v1']['citation_binary']['float']:.3f}\\%"),
        ("SensVOneCAPTriPct", f"{100.0 * sv2_sc['frozen_v1']['citation_tri']['float']:.3f}\\%"),
        ("SensGreggSCDBBinPct", f"{100.0 * sv2_sc['gregg_only']['census_binary']['float']:.3f}\\%"),
        ("SensGreggSCDBTriPct", f"{100.0 * sv2_sc['gregg_only']['census_tri']['float']:.3f}\\%"),
        ("SensGreggCAPBinPct", f"{100.0 * sv2_sc['gregg_only']['citation_binary']['float']:.3f}\\%"),
        ("SensGreggCAPTriPct", f"{100.0 * sv2_sc['gregg_only']['citation_tri']['float']:.3f}\\%"),
        ("SensGardnerSCDBBinPct", f"{100.0 * sv2_sc['gardner_only']['census_binary']['float']:.3f}\\%"),
        ("SensGardnerSCDBTriPct", f"{100.0 * sv2_sc['gardner_only']['census_tri']['float']:.3f}\\%"),
        ("SensGardnerCAPBinPct", f"{100.0 * sv2_sc['gardner_only']['citation_binary']['float']:.3f}\\%"),
        ("SensGardnerCAPTriPct", f"{100.0 * sv2_sc['gardner_only']['citation_tri']['float']:.3f}\\%"),
        ("SensBothSCDBBinPct", f"{100.0 * sv2_sc['both_alternatives']['census_binary']['float']:.3f}\\%"),
        ("SensBothSCDBTriPct", f"{100.0 * sv2_sc['both_alternatives']['census_tri']['float']:.3f}\\%"),
        ("SensBothCAPBinPct", f"{100.0 * sv2_sc['both_alternatives']['citation_binary']['float']:.3f}\\%"),
        ("SensBothCAPTriPct", f"{100.0 * sv2_sc['both_alternatives']['citation_tri']['float']:.3f}\\%"),
        ("SensGreggSCDBBinDec", num6(sv2_sc["gregg_only"]["census_binary"]["float"])),
        ("SensGreggCAPBinDec", num6(sv2_sc["gregg_only"]["citation_binary"]["float"])),
        ("SensBothSCDBBinDec", num6(sv2_sc["both_alternatives"]["census_binary"]["float"])),
        ("SensBothCAPBinDec", num6(sv2_sc["both_alternatives"]["citation_binary"]["float"])),
    ]

    lines = [
        "% Auto-generated by build_paper_assets.py from archived results and extensions.",
        "% Do not edit by hand; run `python3 -B paper/build_paper_assets.py`.",
    ]
    for k, v in macros:
        lines.append(f"\\newcommand{{\\{k}}}{{{v}}}")
    return "\n".join(lines) + "\n"


def build_fig_regimes(data: dict[str, Any]) -> str:
    scdb = data["scdb"]["summaries"]
    top20_scdb = data["top20"]["audited_sensitivity_principal_dissent_SCDB"]
    rows = data["v_primary_rows"]

    specs = [
        ("Primary", scdb["P_primary"]["regime_counts"], scdb["P_primary"]["n_valid"]),
        ("Merge-D", scdb["P_merge_silent_dissent"]["regime_counts"], scdb["P_merge_silent_dissent"]["n_valid"]),
        ("Strict-A", scdb["P_strict_author"]["regime_counts"], scdb["P_strict_author"]["n_valid"]),
        ("Audit-22", top20_scdb["regime_counts"], top20_scdb["n_excl_2_partial_maj"]),
    ]

    def coords(reg: str) -> str:
        pts = []
        for idx, (_, rc, n) in enumerate(specs, start=1):
            pts.append(f"({idx},{100.0 * rc[reg] / n:.2f})")
        return " ".join(pts)

    decades = [1940, 1950, 1960, 1970, 1980, 1990, 2000, 2010, 2020]
    dec_counts: dict[int, Counter[str]] = {d: Counter() for d in decades}
    for r in rows:
        dec = (int(r["term"]) // 10) * 10
        dec_counts[dec][r["regime"]] += 1

    def dec_coords(reg: str) -> str:
        return " ".join(f"({i},{dec_counts[d][reg]})" for i, d in enumerate(decades, start=1))

    return f"""% Auto-generated by build_paper_assets.py
\\begin{{figure}}[t]
\\centering
\\resizebox{{\\textwidth}}{{!}}{{%
\\begin{{tikzpicture}}
\\begin{{axis}}[
  name=panelA,
  ybar stacked,
  bar width=17pt,
  width=0.47\\textwidth,
  height=5.9cm,
  ymin=0, ymax=112,
  ylabel={{Share of Retained Records (\\%)}},
  xtick={{1,2,3,4}},
  xticklabels={{Primary, Merge-D, Strict-A, Audit-22}},
  xticklabel style={{font=\\footnotesize, rotate=18, anchor=east, yshift=-3pt}},
  ytick={{0,20,40,60,80,100}},
  yticklabel style={{font=\\footnotesize}},
  ylabel style={{font=\\footnotesize}},
  ymajorgrids=true,
  grid style={{dashed, gray!35}},
  axis on top=true,
  title={{(a) SCDB 2026 Structural Regimes}},
  title style={{font=\\small\\bfseries}},
  legend style={{at={{(0.5,-0.24)}}, anchor=north, legend columns=4, font=\\footnotesize, draw=none, /tikz/every even column/.append style={{column sep=4pt}}}},
  enlarge x limits=0.22,
]
\\addplot+[ybar, fill=colA, draw=colA!80!black] coordinates {{{coords("A")}}};
\\addplot+[ybar, fill=colB, draw=colB!80!black] coordinates {{{coords("B")}}};
\\addplot+[ybar, fill=colD, draw=colD!80!black] coordinates {{{coords("D")}}};
\\addplot+[ybar, fill=colC, draw=colC!80!black] coordinates {{{coords("C")}}};
\\draw[black, dashed, line width=1.1pt] (axis cs:0.45,50) -- (axis cs:4.55,50);
\\node[anchor=south, font=\\scriptsize, fill=white, fill opacity=0.92, text opacity=1, draw=black!40, rounded corners=1pt, inner sep=1.5pt] at (axis cs:2.5,101.5) {{Dashed line at $A+B=50\\%$}};
\\legend{{Regime A, Regime B, Regime D, Regime C}}
\\end{{axis}}

\\begin{{axis}}[
  name=panelB,
  at={{($(panelA.east)+(1.35cm,0)$)}},
  anchor=west,
  ybar stacked,
  bar width=11pt,
  width=0.49\\textwidth,
  height=5.8cm,
  ymin=0, ymax=76,
  ylabel={{Retained Records ($V_{{\\text{{primary}}}}$)}},
  xtick={{1,2,3,4,5,6,7,8,9}},
  xticklabels={{1940s,1950s,1960s,1970s,1980s,1990s,2000s,2010s,2020s}},
  xticklabel style={{font=\\footnotesize, rotate=35, anchor=east}},
  ytick={{0,20,40,60}},
  yticklabel style={{font=\\footnotesize}},
  ylabel style={{font=\\footnotesize}},
  ymajorgrids=true,
  grid style={{dashed, gray!35}},
  title={{(b) Historical Trajectory by Term Decade}},
  title style={{font=\\small\\bfseries}},
  enlarge x limits=0.09,
]
\\addplot+[ybar, fill=colA, draw=colA!80!black] coordinates {{{dec_coords("A")}}};
\\addplot+[ybar, fill=colB, draw=colB!80!black] coordinates {{{dec_coords("B")}}};
\\addplot+[ybar, fill=colD, draw=colD!80!black] coordinates {{{dec_coords("D")}}};
\\addplot+[ybar, fill=colC, draw=colC!80!black] coordinates {{{dec_coords("C")}}};
\\end{{axis}}
\\end{{tikzpicture}}%
}}
\\caption{{\\textbf{{80-year Supreme Court structural coalition census (SCDB 2026 Release 01, Terms 1946--2025).}}
(a) Regime shares across the prespecified primary reconstruction ($P_{{\\text{{primary}}}}$, $n=241$: A={100.0*scdb['P_primary']['regime_counts']['A']/241:.1f}\\%, B={100.0*scdb['P_primary']['regime_counts']['B']/241:.1f}\\%, C={100.0*scdb['P_primary']['regime_counts']['C']/241:.1f}\\%, D={100.0*scdb['P_primary']['regime_counts']['D']/241:.1f}\\%), silent-dissent merging (Merge-D), strict author splitting (Strict-A), and the top-22 principal-dissent audit sensitivity (Audit-22, excluding \\emph{{Bakke}} and \\emph{{Lockett}}). Odd veto-only decisions ($A+B$) remain above 61\\% across all four variants.
(b) Decade distribution of $V_{{\\text{{primary}}}}$ stacked by structural regime, peaking during the Burger Court (1970s: 68; 1980s: 46) and spanning 75 distinct seat-partition lineups.}}
\\label{{fig:regimes}}
\\end{{figure}}
"""


def build_fig_combinatorics(data: dict[str, Any]) -> str:
    h5 = data["appellate"]["H5_exact"]
    expl = data["exploratory"]
    comb_rows = data["combinatorics"]["U_all_5_9_far_v0"]["rows"]
    v_rows = data["v_primary_rows"]

    rate_by_key: dict[tuple[int, tuple[int, ...], tuple[int, ...]], float] = {}
    for cr in comb_rows:
        key = (int(cr["N"]), tuple(cr["S"]), tuple(cr["D"]))
        rate_by_key[key] = float(cr["binary_rate_float"])

    def parse_vec(s: str) -> tuple[int, ...]:
        return tuple(int(x) for x in s.split("-") if x)

    counts = Counter((int(r["N"]), parse_vec(r["S"]), parse_vec(r["D"]), r["sub_regime"]) for r in v_rows)
    top10 = counts.most_common(10)

    # Panel A values
    unw = h5["unweighted_mean_binary"]["float"]
    half = h5["half_threshold_binary"]["float"]
    scdb_w = h5["scdb_weighted"]["mean_binary"]["float"]
    cap_raw = h5["cite_weighted"]["mean_binary"]["float"]
    expl_cap = expl["CAP_W1500_excl_Gregg_Memoirs"]["H5_cite_binary_float"]
    expl_cl = expl["CourtListener_full_excl_Gregg_Memoirs"]["H5_cite_binary_float"]
    uncon_scdb = h5["sensitivities"]["U_all_5_9_unconstrained_v0"]["scdb_weighted"]["mean_binary"]["float"]

    # Panel B labels & bars
    b_labels = []
    b_freq_zero = []
    b_freq_pos = []
    b_rate_annots = []
    for idx, ((n, s_t, d_t, sub), cnt) in enumerate(top10, start=1):
        s_str = ",".join(str(x) for x in s_t)
        d_str = ",".join(str(x) for x in d_t)
        b_labels.append(f"{{$({s_str})\\mid({d_str})$ [{sub}]}}")
        rate = rate_by_key[(n, s_t, d_t)]
        if rate == 0.0:
            b_freq_zero.append(f"({cnt},{idx})")
            b_rate_annots.append(f"\\node[anchor=west, font=\\tiny, text=colA!85!black] at (axis cs:{cnt + 0.8},{idx}) {{$c=0$}};")
        else:
            b_freq_pos.append(f"({cnt},{idx})")
            b_rate_annots.append(f"\\node[anchor=west, font=\\tiny, text=colC!90!black] at (axis cs:{cnt + 0.8},{idx}) {{$c={rate:.3f}$}};")

    return f"""% Auto-generated by build_paper_assets.py
\\begin{{figure}}[t]
\\centering
\\resizebox{{\\textwidth}}{{!}}{{%
\\begin{{tikzpicture}}
\\begin{{axis}}[
  name=h5A,
  ybar,
  bar width=15pt,
  bar shift=0pt,
  width=0.46\\textwidth,
  height=6.2cm,
  ymin=0, ymax=0.82,
  ylabel={{Mean Binary Conflict Rate $c(S,D)$}},
  xtick={{1,2,3,4,5,6}},
  xticklabels={{Unw. FarEnd, SCDB FarEnd, Raw CAP*, Expl. CAP\\textdagger, Expl. CL\\textdagger, SCDB Uncon.}},
  xticklabel style={{font=\\scriptsize, rotate=28, anchor=east}},
  ytick={{0,0.2,0.4,0.6,0.8}},
  yticklabel style={{font=\\scriptsize}},
  ylabel style={{font=\\footnotesize}},
  ymajorgrids=true,
  grid style={{dashed, gray!35}},
  title={{(a) Modeled conflict rates (H5)}},
  title style={{font=\\small\\bfseries}},
  enlarge x limits=0.14,
  nodes near coords,
  nodes near coords style={{font=\\tiny, /pgf/number format/fixed, /pgf/number format/fixed zerofill, /pgf/number format/precision=3}},
]
\\addplot[fill=gray!55, draw=black] coordinates {{(1,{unw:.4f})}};
\\addplot[fill=colA, draw=colA!70!black] coordinates {{(2,{scdb_w:.4f})}};
\\addplot[fill=colC!80, draw=colC!70!black] coordinates {{(3,{cap_raw:.4f})}};
\\addplot[fill=colB!70, draw=colB!80!black, postaction={{pattern=north east lines, pattern color=white!55!colB}}] coordinates {{(4,{expl_cap:.4f}) (5,{expl_cl:.4f})}};
\\addplot[fill=colD!80, draw=colD!70!black] coordinates {{(6,{uncon_scdb:.4f})}};
\\draw[colA!80!black, dashed, thick] (axis cs:0.4,{half:.4f}) -- (axis cs:6.6,{half:.4f});
\\node[anchor=south, font=\\tiny, fill=white, fill opacity=0.9, text opacity=1, inner sep=1pt] at (axis cs:4.5,{half + 0.015:.4f}) {{H5 50\\% bar ({half:.3f})}};
\\end{{axis}}

\\begin{{axis}}[
  name=h5B,
  at={{($(h5A.east)+(3.05cm,0)$)}},
  anchor=west,
  xbar,
  bar width=8.5pt,
  width=0.40\\textwidth,
  height=6.2cm,
  xmin=0, xmax=53,
  xlabel={{SCDB Decisions in $V_{{\\text{{primary}}}}$ ($n=241$)}},
  ytick={{1,2,3,4,5,6,7,8,9,10}},
  yticklabels={{{", ".join(b_labels)}}},
  y dir=reverse,
  yticklabel style={{font=\\tiny}},
  xticklabel style={{font=\\scriptsize}},
  xlabel style={{font=\\footnotesize}},
  xmajorgrids=true,
  grid style={{dashed, gray!35}},
  title={{(b) Top-10 SCDB Lineups vs.\\ Exact $c(S,D)$}},
  title style={{font=\\small\\bfseries}},
  bar shift=0pt,
  enlarge y limits=0.08,
]
\\addplot[fill=colA, draw=colA!70!black] coordinates {{{" ".join(b_freq_zero)}}};
\\addplot[fill=colC, draw=colC!70!black] coordinates {{{" ".join(b_freq_pos)}}};
{"".join(b_rate_annots)}
\\end{{axis}}
\\end{{tikzpicture}}%
}}
\\caption{{\\textbf{{Why empirical Supreme Court frequencies reduce combinatorial \\emph{{Marks}}-vs-vote conflict by 71.0\\% under \\texttt{{FarEnd}}.}}
(a) Exact rational per-lineup mean binary conflict rates across all 241 valid $N\\in\\{{5,6,7,8,9\\}}$ lineups: unweighted \\texttt{{FarEnd}} ({unw:.4f}), SCDB-weighted ({scdb_w:.4f}; \\textbf{{H5\\textsubscript{{scdb}} Supported}}, $-71.02\\%$), raw CAP $W_{{1500}}$ ({cap_raw:.4f}; *\\texttt{{NotJudged}}, $n=188<200$), exploratory (\\textdagger, hatched) sensitivity excluding \\emph{{Gregg}} and \\emph{{Memoirs}} in CAP ({expl_cap:.4f}) and CourtListener ({expl_cl:.4f}), and SCDB-weighted unconstrained baseline ({uncon_scdb:.4f}).
(b) The 10 most frequent SCDB seat partitions ($S \\mid D$, annotated with exact \\texttt{{FarEnd}} binary conflict rate $c$). Nine of the top ten---including all top eight ({sum(c for _, c in top10[:8])}/241 = {100.0*sum(c for _, c in top10[:8])/241:.1f}\\% of the census)---have \\textbf{{exact binary conflict rate $c=0$}}; only the 9th-ranked spare-vote pattern $(3,2,1)\\mid(3)$ (6 cases) permits monotone binary conflict ($c={rate_by_key[(9, (3, 2, 1), (3,))]:.3f}$).}}
\\label{{fig:combinatorics}}
\\end{{figure}}
"""


def build_fig_appellate(data: dict[str, Any]) -> str:
    app = data["appellate"]
    cap_p = app["H2_H3_primary_CAP_W1500"]
    sens = app["H2_H3_CAP_sensitivities"]
    cl_full = app["H2_H3_CourtListener"]["CL_full_1977_2026"]
    expl = data["exploratory"]
    top20 = data["top20"]
    h6 = app["H6"]
    frames = [
        ("Wfull", "CAP $W_{\\text{full}}$", sens["W_full"]),
        ("W1500", "CAP $W_{1500}$*", cap_p),
        ("W1000", "CAP $W_{1000}$*", sens["W_1000"]),
        ("W500", "CAP $W_{500}$*", sens["W_500"]),
        ("CL", "CL Full", cl_full),
        ("ExplCAP", "Expl. CAP\\textdagger", expl["CAP_W1500_excl_Gregg_Memoirs"]),
        ("ExplCL", "Expl. CL\\textdagger", expl["CourtListener_full_excl_Gregg_Memoirs"]),
    ]
    ab_pts = []
    def whisker(pos,ci,color):
        """Draw the actual two bootstrap quantiles in data coordinates."""
        lo,hi = 100*ci['lo'],100*ci['hi']
        assert 0 <= lo <= hi <= 100
        return (f"\\draw[{color},line width=0.75pt] (axis cs:{pos:.2f},{lo:.2f}) -- (axis cs:{pos:.2f},{hi:.2f}); "
                f"\\draw[{color}] (axis cs:{pos-.064:.3f},{lo:.2f}) -- (axis cs:{pos+.064:.3f},{lo:.2f}); "
                f"\\draw[{color}] (axis cs:{pos-.064:.3f},{hi:.2f}) -- (axis cs:{pos+.064:.3f},{hi:.2f});")
    intervals = []
    c_pts = []
    xlabels = []
    for idx, (_, lbl, d) in enumerate(frames, start=1):
        xlabels.append(lbl)
        ab = d["cluster_boot_AB"]
        cc = d["cluster_boot_C"]
        ab_pts.append(f"({idx-.11:.2f},{100*ab['point']:.2f})")
        c_pts.append(f"({idx+.11:.2f},{100*cc['point']:.2f})")
        intervals.extend([whisker(idx-.11,ab,"colA"),whisker(idx+.11,cc,"colC")])
    st = top20["status_breakdown"]
    h6_pt = 100.0 * h6["primary_W_1500"]["cluster_boot"]["point"]
    h6_lo = 100.0 * h6["primary_W_1500"]["cluster_boot"]["lo"]
    h6_hi = 100.0 * h6["primary_W_1500"]["cluster_boot"]["hi"]
    h6_wf = 100.0 * h6["sensitivities"]["CAP_W_full"]["cluster_boot"]["point"]
    return f"""% Auto-generated by build_paper_assets.py
\\begin{{figure}}[t]
\\centering
\\resizebox{{\\textwidth}}{{!}}{{%
\\begin{{tikzpicture}}
\\begin{{axis}}[
  name=appA,
  width=0.51\\textwidth,
  height=6.2cm,
  ymin=0, ymax=106,
  ylabel={{Citation-Weighted Share (\\%)}},
  xtick={{1,2,3,4,5,6,7}},
  xticklabels={{{", ".join(xlabels)}}},
  xticklabel style={{font=\\footnotesize, rotate=36, anchor=east, yshift=-3pt}},
  ytick={{0,20,40,60,80,100}},
  yticklabel style={{font=\\footnotesize}},
  ylabel style={{font=\\footnotesize}},
  ymajorgrids=true,
  grid style={{dashed, gray!35}},
  title={{(a) Sensitivity to window width}},
  title style={{font=\\small\\bfseries}},
  legend style={{at={{(0.5,-0.38)}}, anchor=north, legend columns=2, font=\\footnotesize, draw=none}},
  enlarge x limits=0.09,
]
\\draw[gray!65, dotted, thick] (axis cs:5.5,0) -- (axis cs:5.5,106);
{chr(10).join(intervals)}
\\addplot+[
  only marks, mark=*, mark size=2.3pt, color=colA,
] coordinates {{
  {" ".join(ab_pts)}
}};
\\addplot+[
  only marks, mark=square*, mark size=2.2pt, color=colC,
] coordinates {{
  {" ".join(c_pts)}
}};
\\legend{{Regimes $A+B$, Regime $C$}}
\\end{{axis}}
\\begin{{axis}}[
  name=appB,
  at={{($(appA.east)+(1.65cm,0)$)}},
  anchor=west,
  ybar,
  bar width=16pt,
  bar shift=0pt,
  width=0.41\\textwidth,
  height=6.2cm,
  ymin=0, ymax=68,
  ylabel={{Share / Audit Rate (\\%)}},
  xtick={{1,2,3,4,5}},
  xticklabels={{All flags, Overlap, Majority, H6 $W_{{1500}}$, H6 $W_{{\\text{{full}}}}$}},
  xticklabel style={{font=\\footnotesize, rotate=36, anchor=east, yshift=-3pt}},
  ytick={{0,20,40,60}},
  yticklabel style={{font=\\footnotesize}},
  ylabel style={{font=\\footnotesize}},
  ymajorgrids=true,
  grid style={{dashed, gray!35}},
  title={{(b) Top-22 Audit \\& H6 Share}},
  title style={{font=\\small\\bfseries}},
  enlarge x limits=0.16,
]
\\addplot[fill=colC, draw=colC!70!black] coordinates {{(1,{100*top20['discrepancy_rate']:.2f})}};
\\addplot[fill=colD, draw=colD!70!black] coordinates {{(2,{100*st['OVERLAPPING_JOINDER']/top20['A']:.2f}) (3,{100*st['PARTIAL_MAJORITY']/top20['A']:.2f})}};
\\addplot[fill=colB, draw=colB!70!black] coordinates {{(4,{h6_pt:.2f}) (5,{h6_wf:.2f})}};
{whisker(4,h6['primary_W_1500']['cluster_boot'],'black')}
{whisker(5,h6['sensitivities']['CAP_W_full']['cluster_boot'],'black')}
\\draw[colC!80!black, dashed, thick] (axis cs:0.4,20) -- (axis cs:3.45,20);
\\draw[colB!80!black, dotted, thick] (axis cs:3.55,15) -- (axis cs:5.6,15);
\\node[anchor=south, font=\\scriptsize] at (axis cs:1,{100*top20['discrepancy_rate'] + 1.0:.2f}) {{9/22}};
\\node[anchor=south, font=\\scriptsize] at (axis cs:2,{100*st['OVERLAPPING_JOINDER']/top20['A'] + 1.0:.2f}) {{6/22}};
\\node[anchor=south, font=\\scriptsize] at (axis cs:3,{100*st['PARTIAL_MAJORITY']/top20['A'] + 1.0:.2f}) {{2/22}};
\\end{{axis}}
\\end{{tikzpicture}}%
}}
\\caption{{\\textbf{{Proximity weights and checks on their interpretation.}} Panel (a) compares citation windows. Circles and squares show weighted shares. Asterisks mark prespecified CAP windows below 200 matched opinions. The two estimates beyond the vertical line exclude \\emph{{Gregg}} and \\emph{{Memoirs}}. Panel (b) shows discrepancies in the high-weight audit (9 of 22, including six overlaps and two partial majorities) and the H6 screen shares. The horizontal lines indicate the 20\\% audit and 15\\% H6 thresholds. Vertical intervals in both panels show the 2.5th and 97.5th percentiles of the lead-level bootstrap.}}
\\label{{fig:appellate}}
\\end{{figure}}
"""


def build_fig_certifier(data: dict[str, Any]) -> str:
    return r"""% Auto-generated by build_paper_assets.py
\begin{figure}[t]
\centering
\resizebox{\textwidth}{!}{%
\begin{tikzpicture}[
  box/.style={draw=black!65, rounded corners=3pt, align=center, font=\small, inner sep=5pt, fill=gray!6, text width=3.2cm},
  core/.style={box, draw=colA!85!black, thick, text width=3.6cm, fill=colA!10},
  outb/.style={box, draw=colB!85!black, text width=5.1cm, fill=colB!10},
  arr/.style={->, >=stealth, thick, draw=black!70},
]
\node[box] (in1) at (0, 2.3) {\textbf{Who voted?}\\Bloc sizes and\\majority quota};
\node[box] (in2) at (0, 0) {\textbf{What is known?}\\Grant, deny or\\unread for each bloc};
\node[box] (in3) at (0, -2.3) {\textbf{Assumptions}\\Dissent restrictions\\and nesting evidence};
\node[core] (mid) at (4.45, 0) {\textbf{Possible readings}\\[3pt]Complete the unread entries in all ways consistent with the inputs. An empty set means the inputs conflict.};
\node[outb] (out1) at (10.25, 2.3) {\textbf{Is the answer settled?}\\Check for a common answer or give two completions with different answers.};
\node[outb] (out2) at (10.25, 0) {\textbf{What still needs reading?}\\Find sets of missing entries that suffice to resolve the question.};
\node[outb] (out3) at (10.25, -2.3) {\textbf{Can the rules disagree?}\\Compare the answers on the same completions and report when the comparison is unavailable.};
\draw[arr] (in1.east) -- ++(0.35,0) |- (mid.162);
\draw[arr] (in2.east) -- (mid.west);
\draw[arr] (in3.east) -- ++(0.35,0) |- (mid.198);
\draw[arr] (mid.18) -- ++(0.35,0) |- (out1.west);
\draw[arr] (mid.east) -- (out2.west);
\draw[arr] (mid.342) -- ++(0.35,0) |- (out3.west);
\end{tikzpicture}%
}
\caption{\textbf{What the verified procedure can tell a reader.} A missing nesting assessment leaves the subset rule unavailable. A verified absence of a nested winner establishes that the rule abstains. For a nonempty set of completions under the pointwise restrictions, the essential entries form the unique least set that settles the answer (Theorems~7 and~9). Additional restrictions can change that conclusion (Theorem~10). Tables~2 and~3 give examples.}
\label{fig:certifier}
\end{figure}
"""


def build_supp_tables(data: dict[str, Any]) -> str:
    lean = data["lean"]
    anomalies = data["anomalies"]
    top20 = data["top20"]
    h6_aud = data["h6_audit"]
    ce = data["certifier"]
    h5 = data["appellate"]["H5_exact"]
    comb = data["combinatorics"]

    out: list[str] = [
        "% Auto-generated by build_paper_assets.py from archived results and extensions."
    ]

    # S1: Complete Lean 4.35.0 theorem inventory
    out.append(r"\subsection*{Table S1. Audited core theorems and their axioms}")
    out.append(r"\footnotesize\setlength{\tabcolsep}{4pt}")
    out.append(r"\begin{longtable}{@{}>{\raggedright\arraybackslash}p{3.8cm}>{\raggedright\arraybackslash}p{8.0cm}>{\raggedright\arraybackslash}p{4.3cm}@{}}")
    out.append(r"\toprule Module & Audited Public Theorem & Axioms Reported by \texttt{\#print axioms} \\ \midrule \endhead")
    for mod_name in [
        "MarksCore.lean",
        "SpatialSeparation.lean",
        "PartialCertifier.lean",
        "CombinatoricsExact.lean",
        "EssentialReads.lean",
        "TableBoundary.lean",
        "MarksPrototype.lean",
    ]:
        thms = lean["modules"][mod_name]["theorems"]
        for tname, axs in sorted(thms.items()):
            short_t = tname.replace("MarksIdentifiability.", "")
            ax_str = ", ".join(axs)
            out.append(
                f"\\texttt{{{tex_escape(mod_name)}}} & \\texttt{{{tex_code(short_t)}}} & \\texttt{{{tex_escape(ax_str)}}} \\\\"
            )
    out.append(r"\bottomrule \end{longtable}\normalsize")

    # S2: 14 Excluded SCDB anomalies (non-floating so heading stays attached)
    out.append(r"\subsection*{Table S2. The 14 type-7 cases excluded from the primary analysis}")
    out.append(r"\begin{center}\scriptsize\setlength{\tabcolsep}{3.5pt}")
    out.append(r"\begin{tabular}{@{}lll>{\raggedright\arraybackslash}p{3.0cm}>{\raggedright\arraybackslash}p{4.3cm}@{}}\toprule")
    out.append(r"Case ID & U.S.\ Cite & Case Name & Failure Code & Reconstructed Detail \\ \midrule")
    for a in anomalies:
        det = a["detail"]
        if "S" in det and isinstance(det["S"], list):
            det_str = f"$N={det['N']}, q={det['q']}, S={det['S']}, D={det['D']}$"
        else:
            det_str = rf"$|S|={det['S']}, |D|={det['D']}$ vs.\ maj={det['majVotes']}, min={det['minVotes']}"
        cite = a["usCite"] if a["usCite"] else "(unassigned)"
        out.append(
            f"\\texttt{{{tex_escape(a['caseId'])}}} & {tex_escape(cite)} & \\emph{{{tex_escape(short_case_name(a['caseName']))}}} & \\texttt{{{tex_code(a['code'])}}} & {det_str} \\\\"
        )
    out.append(r"\bottomrule\end{tabular}\end{center}")

    # S3: Top-22 Official U.S. Reports Audit
    top25_map = {r["caseId"]: r for r in data["appellate"]["top25_cited_V_primary"]}
    out.append(r"\subsection*{Table S3. AI-coded high-weight case audit}")
    out.append(r"\scriptsize\setlength{\tabcolsep}{3pt}")
    out.append(r"\begin{longtable}{@{}rl>{\raggedright\arraybackslash}p{2.5cm}r>{\raggedright\arraybackslash}p{2.0cm}>{\raggedright\arraybackslash}p{1.9cm}>{\raggedright\arraybackslash}p{1.9cm}>{\raggedright\arraybackslash}p{4.3cm}@{}}")
    out.append(r"\toprule Rk & Cite & Case & $w$ & $P_{\text{prim}}$ & Audit & Status & Diagnostic Note \\ \midrule \endhead")
    for r in top20["records"]:
        t25 = top25_map[r["caseId"]]
        w_ex = t25["weight_exact"]
        p_str = f"{r['P_primary_S']}/{r['P_primary_D']} ({r['P_primary_sub_regime']})"
        if r["official_S"] is not None:
            o_str = f"{r['official_S']}/{r['official_D']} ({r['audited_sub_regime']})"
        else:
            pr = "Part. Maj." if r["principal_dissent_regime"] == "PARTIAL_MAJORITY" else r["principal_dissent_regime"]
            o_str = f"--- ({pr})"
        note = r["note"]


        out.append(
            f"{r['rank']} & {tex_escape(r['usCite'])} & \\emph{{{tex_escape(r['caseName'])}}} & {tex_escape(w_ex)} & {tex_escape(p_str)} & {tex_escape(o_str)} & \\texttt{{{tex_code(r['audit_status'])}}} & {tex_escape(note)} \\\\"
        )
    out.append(r"\bottomrule\end{longtable}\normalsize")

    # S4: Selected positives and sampled screen negatives
    out.append(r"\clearpage\normalsize\renewcommand{\arraystretch}{1.17}\subsection*{Table S4. H6 Header Checks on 10 Screen Positives and 20 Screen Negatives}")
    out.append(r"\begin{center}\footnotesize\setlength{\tabcolsep}{4pt}")
    out.append(r"\begin{tabular}{@{}rl>{\raggedright\arraybackslash}p{6.1cm}>{\raggedright\arraybackslash}p{7.1cm}@{}}\toprule")
    out.append(r"\multicolumn{4}{@{}l}{\textbf{A. Ten highest-weight screen positives ($G_{\text{part,screen}}$, AI assessment agrees on 10/10)}} \\ \midrule")
    out.append(r"Rk & U.S.\ Cite & Case & AI-coded header assessment \\ \midrule")
    for r in h6_aud["precision_audit"]["records"]:
        out.append(
            f"{r['rank']} & {tex_escape(r['usCite'])} & \\emph{{{tex_escape(r['caseName'])}}} & {tex_escape(r['basis'])} \\\\"
        )
    out.append(r"\bottomrule\end{tabular}\end{center}")

    out.append(r"\begin{center}\footnotesize\setlength{\tabcolsep}{4pt}")
    out.append(r"\begin{tabular}{@{}rl>{\raggedright\arraybackslash}p{6.1cm}>{\raggedright\arraybackslash}p{7.1cm}@{}}\toprule")
    out.append(r"\multicolumn{4}{@{}l}{\textbf{B. Seeded sample of 20 screen negatives ($L_{\text{H6,audit-neg}}$, 0/20 flagged as misses)}} \\ \midrule")
    out.append(r"\# & U.S.\ Cite & Case & AI-coded header assessment \\ \midrule")
    for idx, r in enumerate(h6_aud["false_negative_audit"]["records"], start=1):
        out.append(
            f"{idx} & {tex_escape(r['usCite'])} & \\emph{{{tex_escape(r['caseName'])}}} & {tex_escape(r['basis'])} \\\\"
        )
    out.append(r"\bottomrule\end{tabular}\end{center}")

    # S5: Combinatorial sensitivities
    out.append(r"\clearpage\normalsize\renewcommand{\arraystretch}{1.24}\subsection*{Table S5. Alternative opinion spaces and weights (H5)}")
    out.append(r"\noindent\small Bin.\ counts binary conflict and Tri.\ counts three-way divergence. The first numeric column weights mathematical lineups equally. The next three average within-lineup rates using Supreme Court Database (SCDB) records or Caselaw Access Project (CAP) links. The final column divides SCDB-weighted binary conflict counts by SCDB-weighted counts of spaces with a nested winner. The singleton space $\{v_0\}$ contains only the original row.\par\normalsize")
    out.append(r"\begin{center}\footnotesize\setlength{\tabcolsep}{4pt}")
    out.append(r"\begin{tabular}{@{}lrrrrr@{}}\toprule")
    out.append(r"Universe \& Mode & Equal Bin. & SCDB Bin. & SCDB Tri. & CAP Bin.* & SCDB ratio \\ \midrule")
    rows_h5 = [
        (r"$U_{\text{all},5\text{--}9}$ (\texttt{FarEnd}, incl.\ $\{v_0\}$) [Primary]", h5["unweighted_mean_binary"]["float"], h5["scdb_weighted"]["mean_binary"]["float"], h5["scdb_weighted"]["mean_tri"]["float"], h5["cite_weighted"]["mean_binary"]["float"], h5["scdb_weighted"]["ratio_of_weighted_sums_binary"]["float"]),
        (r"$U_{\text{all},5\text{--}9}$ (\texttt{FarEnd}, excl.\ $\{v_0\}$)", h5["sensitivities"]["U_all_5_9_far_nov0"]["unweighted_mean_binary"]["float"], h5["sensitivities"]["U_all_5_9_far_nov0"]["scdb_weighted"]["mean_binary"]["float"], h5["sensitivities"]["U_all_5_9_far_nov0"]["scdb_weighted"]["mean_tri"]["float"], h5["sensitivities"]["U_all_5_9_far_nov0"]["cite_weighted"]["mean_binary"]["float"], h5["sensitivities"]["U_all_5_9_far_nov0"]["scdb_weighted"]["ratio_of_weighted_sums_binary"]["float"]),
        (r"$U_{9,\text{all}}$ (112 lineups, \texttt{FarEnd}, incl.\ $\{v_0\}$)", h5["sensitivities"]["U_9_all_far_v0"]["unweighted_mean_binary"]["float"], h5["sensitivities"]["U_9_all_far_v0"]["scdb_weighted"]["mean_binary"]["float"], h5["sensitivities"]["U_9_all_far_v0"]["scdb_weighted"]["mean_tri"]["float"], h5["sensitivities"]["U_9_all_far_v0"]["cite_weighted"]["mean_binary"]["float"], h5["sensitivities"]["U_9_all_far_v0"]["scdb_weighted"]["ratio_of_weighted_sums_binary"]["float"]),
        (r"$U_{55}$ (55 lineups, \texttt{FarEnd}, incl.\ $\{v_0\}$)", h5["sensitivities"]["U_55_far_v0"]["unweighted_mean_binary"]["float"], h5["sensitivities"]["U_55_far_v0"]["scdb_weighted"]["mean_binary"]["float"], h5["sensitivities"]["U_55_far_v0"]["scdb_weighted"]["mean_tri"]["float"], h5["sensitivities"]["U_55_far_v0"]["cite_weighted"]["mean_binary"]["float"], h5["sensitivities"]["U_55_far_v0"]["scdb_weighted"]["ratio_of_weighted_sums_binary"]["float"]),
        (r"$U_{\text{all},5\text{--}9}$ (\texttt{Unconstrained}, incl.\ $\{v_0\}$)", h5["sensitivities"]["U_all_5_9_unconstrained_v0"]["unweighted_mean_binary"]["float"], h5["sensitivities"]["U_all_5_9_unconstrained_v0"]["scdb_weighted"]["mean_binary"]["float"], h5["sensitivities"]["U_all_5_9_unconstrained_v0"]["scdb_weighted"]["mean_tri"]["float"], h5["sensitivities"]["U_all_5_9_unconstrained_v0"]["cite_weighted"]["mean_binary"]["float"], h5["sensitivities"]["U_all_5_9_unconstrained_v0"]["scdb_weighted"]["ratio_of_weighted_sums_binary"]["float"]),
    ]
    for lbl, u, sb, st, cb, rs in rows_h5:
        out.append(f"{lbl} & {u:.6f} & {sb:.6f} & {st:.6f} & {cb:.6f} & {rs:.4f} \\\\")
    out.append(r"\bottomrule\end{tabular}")
    out.append(r"\par\vspace{2pt}\small{\par\smallskip\noindent *Raw CAP $W_{1500}$ ($n=188<200$) is formally \texttt{NotJudged} under Stopping Rule~\#2.}")
    out.append(r"\end{center}")

    # S6: Tier 1, Tier 2, and Segregated Tier 3 Certifier tables
    def fmt_out(o: dict[str, Any]) -> str:
        st = o["status"]
        if st == "certified":
            return f"cert:{o['value']}"
        if st == "ambiguous":
            return "ambig"
        return st

    def fmt_marks(m: dict[str, Any]) -> str:
        if m["outer"] == "unavailable":
            return "unavail"
        return fmt_out(m["result"])

    sep = dict(forcedAgree="A",forcedDisagree="D",assumptionDependent="X",
               subsetAbstains="N",subsetUncertified="U",inconsistent="I")
    out.append(r"\medskip")
    out.append(r"\subsection*{Table S6. Finite synthetic examples (\texttt{S01}--\texttt{S06}, 13 Variants)}")
    out.append(r"\begin{center}\footnotesize\setlength{\tabcolsep}{3pt}")
    out.append(r"\begin{tabular}{@{}llllllllll@{}}\toprule")
    out.append(r"ID & $S/D$ & Mode & $\rho$ & Cert. & Marks & Votes & Plain & $M_{\text{Votes}}$ & V,M / V,Sh \\ \midrule")
    for r in ce["tier1_synthetic_S01_S06"]:
        mode_s = "Far" if r["mode"] == "monotoneFarEnd" else "Unc"
        rho_s = "".join(r["rho"])
        tc = r["table_verified_cert"]
        tc_s = f"nest({tc[1]})" if tc[0] == "certifiedNested" else "noSub"
        mv = "none" if r["minRes_Votes"] is None else str(r["minRes_Votes"])
        sep_s = sep[r["Sep_Votes_Marks"]["status"]] + "/" + sep[r["Sep_Votes_Shared"]["status"]]
        out.append(
            f"\\texttt{{{tex_escape(r['id'])}}} & {tex_escape(str(r['S']))}/{tex_escape(str(r['D']))} & {mode_s} & \\texttt{{{rho_s}}} & {tc_s} & {tex_escape(fmt_marks(r['MarksSubset']))} & {tex_escape(fmt_out(r['FullVotes3']))} & {tex_escape(fmt_out(r['PlainRefusal']))} & \\texttt{{{tex_escape(mv)}}} & \\texttt{{{tex_escape(sep_s)}}} \\\\"
        )
    out.append(r"\bottomrule\end{tabular}\end{center}")
    out.append(r"\noindent\small\textbf{Reading Tables S6 and S7.} $S/D$ gives winning and dissenting weights in bloc order. The entries of $\rho$ give grant (G), deny (D) or unread (?). Indices start at zero. Far imposes monotone dissent and Unc permits crossover.\par\smallskip\noindent Marks denotes the subset rule, Votes three-way voting and Plain asymmetric plain refusal. A certified result has the prefix \texttt{cert}. The other outputs mark ambiguity, inconsistency or unavailable information. $M_{\text{Votes}}$ lists minimal resolving sets.\par\smallskip\noindent The last column compares voting with the subset rule (V,M) and, in S6, with shared agreement (V,Sh). A, D and X in the separation columns indicate forced agreement, forced disagreement and dependence on the completion. I indicates inconsistency, N subset abstention and U unavailable inclusion information. In a certificate, $\mathrm{nest}(i)$ or $n_i$ denotes a nested winner $i$, \texttt{noSub} or a dash means no subset and a question mark means unassessed. Empty brackets inside a resolving family indicate no further readings are necessary.\normalsize")

    out.append(r"\clearpage\normalsize\subsection*{Table S7. Stipulated legal examples and control}\noindent Each pair holds the assumed readings fixed while changing the rule for dissent. The final row checks that the input screen rejects a majority opinion. The case names identify the inspiration for the inputs. See the key under Table~S6 for the outputs.\par\medskip")
    out.append(r"\footnotesize\setlength{\tabcolsep}{2.9pt}")
    out.append(r"\begin{longtable}{@{}l>{\raggedright\arraybackslash}p{2.15cm}lllllllll@{}}")
    out.append(r"\toprule ID & Case & $S/D$ & Cert. & Mode & $\rho$ & Marks & Votes & Plain & $M_{\text{Votes}}$ & V,M \\ \midrule \endhead")
    for r in ce["tier2_doctrinal_D01_D11_and_C01"]["illustrations"]:
        mode_s = "Far" if r["mode"] == "monotoneFarEnd" else "Unc"
        rho_s = "".join(r["rho"])
        mv = "none" if r["minRes_Votes"] is None else str(r["minRes_Votes"])
        prec = dict(D01="Rapanos",D02="Rapanos",D03="Freeman",D04="Fullilove",D05="Fullilove",
                    D06="Santos",D07="Shady Grove",D08="Apodaca",D09="Tidewater",D10="Asahi",D11="McDonald")[r["id"]]
        ct,idx = r["stipulated_cert"]
        cert_s = ("$n_"+str(idx)+"$" if ct == "certifiedNested" else ("---" if ct=="certifiedNoSubset" else "?"))
        weights = ",".join(map(str,r['S']))+"/"+(",".join(map(str,r['D'])) or "---")
        out.append(
            f"\\texttt{{{tex_escape(r['id'])}}} & \\emph{{{tex_escape(prec)}}} & {weights} & {cert_s} & {mode_s} & \\texttt{{{rho_s}}} & {tex_escape(fmt_marks(r['MarksSubset']))} & {tex_escape(fmt_out(r['FullVotes3']))} & {tex_escape(fmt_out(r['PlainRefusal']))} & \\texttt{{{tex_escape(mv)}}} & \\texttt{{{sep[r['Sep_Votes_Marks']['status']]}}} \\\\"
        )
    out.append(r"\midrule \texttt{C01} & \emph{Marks} & 5/4 & \multicolumn{8}{l}{Rejected by \texttt{ValidFractured} because one winning bloc reaches $q=5$.} \\")
    out.append(r"\bottomrule\end{longtable}\normalsize")

    out.append(r"\clearpage")
    out.append(r"\normalsize\subsection*{Table S8. Retrospective examples using the 15 archived splits}")
    out.append(r"\footnotesize\setlength{\tabcolsep}{3pt}")
    out.append(r"\begin{longtable}{@{}rll>{\raggedright\arraybackslash}p{3.6cm}lllll@{}}")
    out.append(r"\toprule $n$ & Later cite & $S/D$ & Precedent & $\rho_{\text{orig}}$ & V/Sh & Audit V/Sh & $M_{\text{Sh}}$ & CF (Unc/Far) \\ \midrule \endhead")
    for s in ce["tier3_segregated_batch02_diagnostic"]["splits"]:
        prec = s["decision"].split(",")[0]


        rho_o = "".join(s["rho_archived"])
        orig_vs = f"{s['archived_unconstrained_FullVotes3']['value'][0].upper()}/{s['archived_unconstrained_SharedAgreement']['value'][0].upper()}"
        nv = s["n1_unconstrained_FullVotes3"]
        ns = s["n1_unconstrained_SharedAgreement"]
        n1_vs = f"{'A' if nv['status']=='ambiguous' else nv['value'][0].upper()}/{'A' if ns['status']=='ambiguous' else ns['value'][0].upper()}"
        msh = str(s["n1_unconstrained_minRes_Shared"])
        cf = f"{s['counterfactual_no_dissent_unc_Votes'][:3]}/{s['counterfactual_no_dissent_far_Votes'][:4]}"
        flag = "*" if s["n1_flagged"] else ""
        out.append(
            f"{s['n']}{flag} & {tex_escape(s['cite'])} & {tex_escape(str(s['archived_S']))}/{tex_escape(str(s['archived_D']))} & \\emph{{{tex_escape(prec)}}} & \\texttt{{{rho_o}}} & {orig_vs} & {n1_vs} & \\texttt{{{tex_escape(msh)}}} & {cf} \\\\"
        )
    out.append(r"\bottomrule\end{longtable}\normalsize")
    out.append(r"\noindent\small{*Uncertain winning-bloc splits ($n \in \{10, 14, 22\}$). The V/Sh columns report voting and shared agreement before and after recoding. D means deny, O open and A ambiguous. $M_{\text{Sh}}$ gives the minimal resolving sets for shared agreement after recoding. CF replaces each dissenting reading with \texttt{?}. The final column gives the ambiguous (amb) or certified (cert) voting result in each mode. Recorded direction was opposite in 14 rows and the same in row 10. These retrospective comparisons use outcome information and are excluded from H1--H6.}")

    # S9: v2 post-hoc same-regime bloc-size sensitivity, census drivers & Theorem 2(b) finite regression
    sv2 = data["sensitivity_v2"]
    sr = sv2["same_regime_bloc_size_sensitivity"]
    sc = sr["scenarios"]
    cd = sv2["census_drivers"]
    reg2b = sv2["theorem_2b_finite_regression"]
    out.append(r"\par\normalsize\subsection*{Table S9. Changing bloc size within a regime}")
    out.append(r"\begin{center}\footnotesize\setlength{\tabcolsep}{4pt}")
    out.append(r"\begin{tabular}{@{}lrrrr@{}}\toprule")
    out.append(r"\multicolumn{5}{@{}l}{\textbf{A. Fixed weights under monotone dissent including $\{v_0\}$, with 9/22 audit flags unchanged}} \\ \midrule")
    out.append(r"Partition (CAP weight sums to 188) & SCDB Bin. & SCDB Tri. & CAP Bin.* & CAP Tri.* \\ \midrule")
    for lbl, key in (
        ("Primary grouping", "frozen_v1"),
        (r"\emph{Gregg} only ($3{+}1{+}1{+}1{+}1 \to 3{+}3{+}1$; $D=1{+}1$)", "gregg_only"),
        (r"\emph{Gardner} only ($3{+}1{+}1{+}1{+}1{+}1\mid 1 \to 3{+}1{+}1{+}1{+}1\mid 1{+}1$)", "gardner_only"),
        ("Both alternatives jointly", "both_alternatives"),
    ):
        row = sc[key]
        out.append(
            f"{lbl} & {100.0*row['census_binary']['float']:.3f}\\% & {100.0*row['census_tri']['float']:.3f}\\% & "
            f"{100.0*row['citation_binary']['float']:.3f}\\% & {100.0*row['citation_tri']['float']:.3f}\\% \\\\"
        )
    out.append(r"\bottomrule\end{tabular}")
    out.append(
        rf"\end{{center}}\small\noindent\textbf{{B. Why the mean changes.}} "
        rf"Equal weighting of mathematical lineups gives {cd['equal_mathematical_lineup_weight']['count_in_C']}/241 in Regime~C "
        rf"(mean within C of {100.0*cd['equal_mathematical_lineup_weight']['mean_binary_given_C']['float']:.2f}\%), "
        rf"versus equal retained-record weight with {cd['equal_retained_record_weight']['count_in_C']}/241 in C "
        rf"(mean within C of {100.0*cd['equal_retained_record_weight']['mean_binary_given_C']['float']:.2f}\%, "
        rf"{cd['retained_zero_binary_conflict_count']}/241 zero binary conflict, {cd['retained_zero_tri_divergence_count']}/241 zero three-way divergence).\par\smallskip\noindent "
        rf"\textbf{{C. Checks on the calculations.}} Testing Theorem~2(b) on {reg2b['total_combinations']:,} two-row combinations of lineups, rows and nested indices gave "
        rf"{reg2b['unmodified_printed_failures']:,} failures when omitting $k.r(x)=\mathsf{{false}}$ and {reg2b['guarded_lean_matching_failures']} failures for the guarded Lean-matching statement. "
        rf"Independent union-mask dynamic programming verified all {sv2['combinatorics_890_crosscheck']['total_rows_verified']}/890 rows across all 5 combinatorial universes. "
        rf"\par\smallskip\noindent *Raw CAP $W_{{1500}}$ ($n=188<200$) remains formally \texttt{{NotJudged}}.\par\normalsize"
    )
    d = json.loads((STUDY_DIR / 'extensions/diagnostics.json').read_text())
    b,p,g = d["baselines"],d["pinpoints"],d["groups"]
    out.append(r"""\clearpage
\renewcommand{\arraystretch}{1.17}\section*{Table S10. Exploratory checks on the primary model}
\noindent Each row uses the original quota, monotone dissent and spaces including the original row. These comparisons were developed after the primary results. Percentages are rounded. Exact fractions and individual links are in \texttt{extensions/diagnostics.json} and \texttt{extensions/gregg\_links.json}.

\subsection*{A. Changing the reference population}
\begin{center}
\begin{tabular}{@{}lrrr@{}}\toprule
Unit receiving equal weight & Units & Binary conflict & Three-way divergence \\ \midrule""")
    for key,label in [('all_lineups','All mathematical lineups'),('one_per_N_S','Distinct bench sizes and winning weights'),
                      ('observed_lineups','Distinct lineups in the retained records'),('records','Retained SCDB records')]:
        z = b[key]
        out.append(f"{label} & {z['count']} & {z['binary']['percent']:.2f}\\% & {z['three_way']['percent']:.2f}\\% "+r"\\")
    out.append(r"""\bottomrule\end{tabular}\end{center}
\noindent A second computation sums over nonempty subsets $J$ of winner indices required to be nested. On rows with a winning refusal, each member of $J$ must refuse. For $m$ winners this leaves $2^{m-|J|}$ masks. Count all subsets of these masks and then count those using only masks with grant weight below $q$ (binary) or $N-q+1$ (three-way). The difference counts spaces with conflict for $J$. Use alternating signs $(-1)^{|J|+1}$ and multiply by $2^{2^k-1}$ for $k$ dissenting blocs. This reconstructs the three raw counts for each of the 241 mathematical lineups. This factorization uses the singleton and the monotone restriction. It is checked in Python separately from Theorem~8.

\subsection*{B. Changing the grouping rule at fixed weights}
\begin{center}
\begin{tabular}{@{}lrrrrrrr@{}}\toprule
Added links & Changed & A & B & C & D & SCDB binary & CAP binary \\ \midrule""")
    for key,label in [('primary','None (primary)'),('coauthor','Code 3 to 2 on either side'),('all_dissent','All within the dissent')]:
        z = g[key]
        out.append(f"{label} & {len(z['changed'])} & "+" & ".join(str(z['regimes'][l]) for l in 'ABCD')+
                   f" & {z['census_binary']['percent']:.2f}\\% & {z['proximity_binary']['percent']:.2f}\\% "+r"\\")
    out.append(r"""\bottomrule\end{tabular}\end{center}
\noindent Each variation starts from the primary partition. The first merges same-side writer links from coauthors. The second merges all same-side dissent links without regard to authorship. Record selection and the 188 units of proximity weight remain fixed. Changes count records whose bloc sizes change.

\subsection*{C. Changing the text used to link \emph{Gregg}}
\begin{center}
\begin{tabular}{@{}lrrrr@{}}\toprule
Text rule & Opinions & Targets & \emph{Gregg} weight & CAP binary \\ \midrule""")
    for key,label in [('original','Primary search'),('mask_quoting','Mask explicit quotation citation'),('omit_local_gregg_links','Drop target on local pinpoint')]:
        z = p[key]
        out.append(f"{label} & {z['matched']} & {z['targets']} & {z['gregg_weight']} & {z['binary']['percent']:.2f}\\% "+r"\\")
    out.append(r"""\bottomrule\end{tabular}\end{center}
\noindent Among 76 records, the same 68 contain the pinpoint in the raw record, selected lead and at least one individual window of 1,500 characters on each side of a \emph{Marks} match. The expression matches 428 U.S., an optional starting page 153, page 169 and note 15, allowing specified punctuation and spaces. The narrower check requires the words \emph{quoting Gregg v.\ Georgia,} immediately before that citation. We replace the matched span and an immediately adjacent 96 S.\ Ct.\ 2909 parallel cite with spaces, holding all window offsets fixed. Of 54 records with the cue, four remain linked through another unmasked key. The broader stress test removes all \emph{Gregg} keys in the 68 local matches. For each variant, divide unit weight equally among the surviving targets of an opinion. Omit opinions with none left.

\medskip\noindent The two text checks retain the primary coalition rule. Their target sets may contain substantive as well as incidental links. Neither supports an estimate of the proportion of courts following a particular reading. All primary stopping decisions remain in force.""")
    extra = json.loads((STUDY_DIR / "extensions/robustness.json").read_text())
    drop = extra["single_deletions"]
    others = sorted((v["binary"]["percent"], cid) for cid, v in drop.items() if cid != "1975-173")
    records = {r["caseId"]: r for r in data["v_primary_rows"]}
    out.append(r"""\clearpage
\section*{Table S11. How much rests on a single precedent or a single label?}
\noindent The following exploratory checks were developed after inspection of the results. They keep the original opinion search, coalition model and stopping rules. The replication archive stores the multiset of matched target sets and all 55 deletions in \texttt{extensions/robustness.json}.

\subsection*{A. Remove one target and recompute weights}
For each of the 55 targets, remove that target everywhere, drop opinions left with no match and divide each surviving opinion's unit equally among its remaining targets. The denominator is the number of surviving opinions. The table shows the primary frame, the result for \emph{Gregg}, and the two extremes among the other 54 deletions.

\begin{center}
\begin{tabular}{@{}lrr@{}}\toprule
Removed precedent & Matched opinions & Binary mean \\ \midrule""")
    out.append(r"None & 188 & 28.71\% \\")
    for cid in ("1975-173", others[0][1], others[-1][1]):
        row = drop[cid]
        out.append(f"{records[cid]['usCite']} & {row['matched']} & {row['binary']['percent']:.2f}" + r"\% \\")
    out.append(r"""\bottomrule\end{tabular}\end{center}
\noindent With $m>1$ original targets, each survivor gains $1/[m(m-1)]$ when one is removed. An independent calculation applies these increments to the archived fractional weights and reproduces each mean. The exercise holds the text fixed. It redistributes every surviving shared link but cannot simulate how courts might have written their opinions in the absence of a precedent. No deletion supplies an eligible primary test.

\subsection*{B. Check positive evidence of overlap}
We searched the opening text of the dissenting writings in all 22 selected records, without reading the audit classifications into the search. A witness is a dissenter who also joins a different dissent. We look for an explicit first-person joinder at the start of a dissent or the author's name or chief-justice title in another dissent's full joinder line. The list below gives the author and the writer joined. An opinion can contribute more than one pair. Each case counts once.

\begin{center}
\begin{tabular}{@{}ll@{}}\toprule
Decision & Dissenter $\rightarrow$ writer joined \\ \midrule""")
    for cid, hits in sorted(extra["dissent_witnesses"].items(), key=lambda p: records[p[0]]["usCite"]):
        out.append(records[cid]["usCite"] + " & " +
                   ", ".join(a + r" $\rightarrow$ " + b for a,b in hits) + r" \\")
    out.append(r"""\bottomrule\end{tabular}\end{center}
\noindent The pattern was designed with the disputed records in view. It can miss unconventional headings, OCR errors and implicit joins. A miss carries no negative inference. A positive match still requires checking the identities and scope of the joinder. If all six readings hold, the audit rule triggers even with zero other discrepancies. At least five of the nine original flags would have to be overturned to fall to four or fewer, assuming no new flags. This calculation does not measure reader agreement.

\subsection*{C. Consequences of setting all audit labels aside}
The empirical coalition distribution, exact conditional rates, appellate linkage and H6 screen use database fields or programmed searches. Their point estimates and coverage decisions do not depend on the 52 classifications. Without the classifications one loses the full nine-case breakdown, the audit-based regroupings and the H6 sample assessment. Neither the 10 positive checks nor the 20 negative checks identify population precision or sensitivity. Independent legal readings would be needed to assess classification accuracy.""")



    return "\n".join(out) + "\n"


def build_claims_csv(data: dict[str, Any]) -> str:
    """Deterministically generate claims.csv directly from committed results/*.json
    and results/v_primary_census.csv so numerical metrics, verdicts, and figure/theorem
    locations are derived programmatically and verified by raw-byte equality under `--verify`."""
    lean = data["lean"]["modules"]
    scdb_s = data["scdb"]["summaries"]
    p = scdb_s["P_primary"]
    pm = scdb_s["P_merge_silent_dissent"]
    ps = scdb_s["P_strict_author"]
    sh = data["scdb"]["variant_shifts"]
    sa = data["scdb_audit"]
    ext = data["extraction_audit"]
    app = data["appellate"]
    cap_p = app["H2_H3_primary_CAP_W1500"]
    cap_s = app["H2_H3_CAP_sensitivities"]
    cl_f = app["H2_H3_CourtListener"]["CL_full_1977_2026"]
    h5 = app["H5_exact"]
    h6 = app["H6"]
    expl = data["exploratory"]
    top20 = data["top20"]
    h6a = data["h6_audit"]
    comb = data["combinatorics"]
    ce = data["certifier"]
    vrows = data["v_primary_rows"]
    sv2 = data["sensitivity_v2"]
    sv2_reg = sv2["theorem_2b_finite_regression"]
    sv2_sr = sv2["same_regime_bloc_size_sensitivity"]
    sv2_sc = sv2_sr["scenarios"]
    sv2_cd = sv2["census_drivers"]

    total_thms = sum(m["theorem_count"] for m in lean.values())
    distinct_lu = len(set((r["N"], r["S"], r["D"]) for r in vrows))
    top8 = sum(c for _, c in Counter((r["N"], r["S"], r["D"]) for r in vrows).most_common(8))
    u_tri = float(comb["U_all_5_9_far_v0"]["unweighted_mean_tri"]["float"])
    s_tri = float(h5["scdb_weighted"]["mean_tri"]["float"])
    tri_red = 100.0 * (u_tri - s_tri) / u_tri
    gregg_share = 100.0 * app["top25_cited_V_primary"][0]["share"]
    memoirs_share = 100.0 * app["top25_cited_V_primary"][4]["share"]
    t3 = ce["tier3_segregated_batch02_diagnostic"]

    # Programmatic exact step-by-step Top-22 CAP W_1500 sensitivity decomposition
    dec = compute_top22_cap_decomposition(data)
    s1_tot = dec["tot1"]
    s1_a, s1_b, s1_ab = 100.0 * dec["s1_a"], 100.0 * dec["s1_b"], 100.0 * dec["s1_ab"]
    s2_a, s2_b = 100.0 * dec["s2_a"], 100.0 * dec["s2_b"]
    s3_a, s3_b, s3_ab = 100.0 * dec["s3_a"], 100.0 * dec["s3_b"], 100.0 * dec["s3_ab"]

    rows = [
        (
            "C01",
            "Abstract; Sec 1; Sec 3; Supp S1",
            "formal_lean",
            "Lean 4.35.0 library compiles cold with zero warnings and standard axioms only across all 7 modules",
            (
                f"7 modules (MarksCore {lean['MarksCore.lean']['theorem_count']}; "
                f"SpatialSeparation {lean['SpatialSeparation.lean']['theorem_count']}; "
                f"PartialCertifier {lean['PartialCertifier.lean']['theorem_count']}; "
                f"CombinatoricsExact {lean['CombinatoricsExact.lean']['theorem_count']}; "
                f"EssentialReads {lean['EssentialReads.lean']['theorem_count']}; "
                f"TableBoundary {lean['TableBoundary.lean']['theorem_count']}; "
                f"MarksPrototype {lean['MarksPrototype.lean']['theorem_count']}): "
                f"{total_thms} audited public theorems (185 total theorem declarations); "
                "0 warnings; 0 sorry/admit/native_decide; axioms limited to propext, Quot.sound, Classical.choice"
            ),
            "results/lean_audit.json; lean/MarksCore.lean; lean/SpatialSeparation.lean; lean/PartialCertifier.lean; lean/CombinatoricsExact.lean; lean/EssentialReads.lean; lean/TableBoundary.lean; lean/MarksPrototype.lean",
            "python3 -B replay.py --no-external",
        ),
        (
            "C02",
            "Abstract; Sec 3 (Thm 1-5)",
            "formal_lean",
            "Sharp NoSplitMajority equivalence (strictly weaker than FarEnd when every winning bloc is pivotal), guarded Theorem 2(b) conflict decomposition, odd-unanimous all-blocs-spare, MECE 4-regime partition, even-bench D1/D2 tie dichotomy, and Regimes A/B/D2 coincidence",
            (
                f"{lean['MarksCore.lean']['theorem_count']} audited theorems in MarksCore.lean including "
                "votes_iff_plain_iff_noSplitMajority, needed_iff_noSplitMajority_under_farend, "
                "noSplitMajority_strictly_weaker_than_farend (conditioned on Needed), subset_conflict_decomp "
                "(requiring refusal guard k.r(x)=false in both branches; finite regression over "
                f"{sv2_reg['total_combinations']:,} lineup/row/nested-index combinations confirms "
                f"{sv2_reg['guarded_lean_matching_failures']} failures vs {sv2_reg['unmodified_printed_failures']:,} without guard), "
                "odd_unanimous_every_bloc_spare, regimes_mece, even_bench_tie_subset_realizable, "
                "regimes_A_B_D2_monotone_coincidence, and regime_A_split_follows_dissent"
            ),
            "lean/MarksCore.lean; results/lean_audit.json; results/sensitivity_v2.json",
            "python3 -B replay.py --no-external",
        ),
        (
            "C03",
            "Sec 3 (Thm 6)",
            "formal_lean",
            "Tied-tier 1D threshold separation sharpening Kornhauser & Sager (1993) and Stearns (2021) plus exact frozen 2D cross-cutting non-nesting (conditional on stated threshold and tie assumptions; no empirical judicial-ideology claim)",
            (
                f"{lean['SpatialSeparation.lean']['theorem_count']} audited theorems in SpatialSeparation.lean: "
                "Grant-vs-Deny separation iff q <= size(S) - W_min; even-bench Tie-vs-Deny separation iff "
                "exists c > t_min with surv(c) = q - 1 (witness S=(4,1,1), D=(2)); 2D non-nesting under exact "
                "forall o in S, not ImpliesBoth o + cross_cutting_2D_iff_bloc_admitted"
            ),
            "lean/SpatialSeparation.lean; results/lean_audit.json",
            "python3 -B replay.py --no-external",
        ),
        (
            "C04",
            "Abstract; Sec 1; Sec 4 (Thm 7); Sec 8 (Thms 9-10); Fig 1; Table 2",
            "formal_lean",
            "Sound-and-complete 3-valued PartialCertifier (Thm 7), exact essential-read uniqueness under pointwise guards (Thm 9), and general-table partial-cube boundary (Thm 10)",
            (
                f"{lean['PartialCertifier.lean']['theorem_count']} audited theorems in PartialCertifier.lean + "
                f"{lean['EssentialReads.lean']['theorem_count']} audited theorems in EssentialReads.lean + "
                f"{lean['TableBoundary.lean']['theorem_count']} audited theorems in TableBoundary.lean "
                "(coordinatewise-AND closure, source-first clearing path, necessity, sufficiency, unique least resolving set "
                "some [essentialIndices] for nonempty consistentCompletions, {00,11} counterexample, fixed-function intersection "
                "characterization E = intersection of all resolving sets, least/unique-inclusion-minimal iff E resolves, "
                "{a=b, a XOR c} nonempty-E witness, unique-min-cardinality-not-least witness, 3-way universal equivalence across "
                "all deterministic functions <-> connected coordinate slices <-> isometric hypercube subgraph, and guarded-table corollary); "
                "30 live Lean<->Python cases (3 or 4 blocs, 12 tested outputs) + 54,998 Python-only Theorem 9 checks + "
                "exhaustive n=1,2,3 Theorem 10 check (273 tables, 147 isometric, 6,648 labelings, 52,816 sets, 632 multiple-minimal, 0 discrepancies) "
                "in tests/test_all.py; exact enumeration bound |C|<=2^|U(rho)|<=512 for modeled benches of <=9 Justices"
            ),
            "lean/PartialCertifier.lean; lean/EssentialReads.lean; lean/TableBoundary.lean; src/certifier_eval.py; tests/test_all.py; results/lean_audit.json; results/sensitivity_v2.json",
            "python3 -B -m unittest discover -v -s tests",
        ),
        (
            "C05",
            "Sec 4; Sec 6.2 (Thm 8); Table 2; Supp S6; Supp S9",
            "formal_lean",
            "General finite inclusion-exclusion identities, independent 890-row union-mask cross-check across all 5 combinatorial universes, plus kernel-checked synthetic, doctrinal, odd-unanimous, and majority-control witnesses",
            (
                f"{lean['CombinatoricsExact.lean']['theorem_count']} audited theorems in CombinatoricsExact.lean "
                "(axioms propext and Quot.sound only): substantive tactic proofs for inclusion_exclusion_pointwise, "
                "inclusion_exclusion_family, witness_odd_unanimous_4_3_2, and control_C01_majority_rejected; "
                f"pure-rfl checks for all {len(ce['tier1_synthetic_S01_S06'])} Tier 1 S01-S06 variants, "
                "witness_D03_Freeman_uncertified, and witness_D08_Apodaca_inconsistent (Unconstrained); "
                f"independent union-mask DP confirms all {sv2['combinatorics_890_crosscheck']['total_rows_verified']}/890 rows across 5 universes"
            ),
            "lean/CombinatoricsExact.lean; results/certifier_eval.json; results/lean_audit.json; results/combinatorics.json; results/sensitivity_v2.json",
            "python3 -B -m unittest discover -v -s tests",
        ),
        (
            "C06",
            "Abstract; Sec 5; Sec 6.1; Table 4; Supp S2",
            "confirmatory",
            "SCDB 2026 Release 01 structurally admissible fractured-record census and audited exclusions (conditional on SCDB reconstruction; top-22 audit notes 2 partial majorities)",
            (
                f"{sa['total_scdb_cases']:,} total SCDB cases; {sa['total_decisionType_7']} decisionType==7; "
                f"{p['n_valid']} structurally admissible records (V_primary, Terms 1946-2022, {distinct_lu} distinct lineups, "
                f"{p['parity_counts']['odd']} odd / {p['parity_counts']['even']} even); "
                f"{len(data['anomalies'])} audited anomalies ({sa['anomaly_summary']['SINGLE_BLOC_MAJORITY']} SINGLE_BLOC_MAJORITY, "
                f"{sa['anomaly_summary']['VOTE_COUNT_MISMATCH']} VOTE_COUNT_MISMATCH, "
                f"{sa['anomaly_summary']['BELOW_QUORUM']} BELOW_QUORUM); "
                f"{sa['non_participating_justice_rows_excluded']} non-participating Justice rows excluded; "
                f"{sa['global_nonunique_reporter_keys']} global nonunique reporter keys excluded"
            ),
            "results/scdb_census_summary.json; results/scdb_audit.json; results/anomalies.json; results/v_primary_census.csv",
            "python3 -B replay.py --external-dir \"$EXTERNAL_DIR\" --scdb-only",
        ),
        (
            "C07",
            "Abstract; Sec 6.1; Table 4; Fig 2",
            "confirmatory",
            "Primary H1: Odd veto-only dominance in SCDB 2026 coalition geometry (Supported; Wilson intervals are the registered decision convention conditional on reconstruction)",
            (
                f"A+B = {p['AB_wilson']['k']}/{p['n_valid']} = {100*p['AB_wilson']['p']:.2f}% "
                f"(95% Wilson CI [{100*p['AB_wilson']['lo']:.2f}%, {100*p['AB_wilson']['hi']:.2f}%], L_AB > 0.50); "
                f"C = {p['C_wilson']['k']}/{p['n_valid']} = {100*p['C_wilson']['p']:.2f}% "
                f"([{100*p['C_wilson']['lo']:.2f}%, {100*p['C_wilson']['hi']:.2f}%], U_C < 0.35; "
                f"C1={p['sub_regime_counts']['C1']}, C2={p['sub_regime_counts']['C2']}); "
                f"D = {p['regime_counts']['D']}/{p['n_valid']} = {100*p['regime_counts']['D']/p['n_valid']:.2f}% "
                f"(D1={p['sub_regime_counts']['D1']}, D2={p['sub_regime_counts']['D2']}); "
                f"full monotone-non-identifiable A+B+D2 = {p['ABD2_wilson']['k']}/{p['n_valid']} = {100*p['ABD2_wilson']['p']:.2f}% "
                f"([{100*p['ABD2_wilson']['lo']:.2f}%, {100*p['ABD2_wilson']['hi']:.2f}%]); "
                f"P_merge_silent_dissent ({sh['P_merge_silent_dissent']['same_regime_on_shared']}/241 identical, {pm['H1_verdict']}); "
                f"P_strict_author ({sh['P_strict_author']['same_regime_on_shared']}/241 identical, n={ps['n_valid']}, "
                f"{100*ps['AB_wilson']['p']:.2f}%/{100*ps['C_wilson']['p']:.2f}%, {ps['H1_verdict']})"
            ),
            "results/scdb_census_summary.json; results/headline_summary.json",
            "python3 -B replay.py --external-dir \"$EXTERNAL_DIR\" --scdb-only",
        ),
        (
            "C08",
            "Abstract; Sec 6.1; Table 4; Fig 2",
            "confirmatory",
            "Primary H4: Empirical prevalence outside odd single-dissent Regime A (Supported, qualified by Stopping Rule #3)",
            (
                f"B+C+D = {p['notA_wilson']['k']}/{p['n_valid']} = {100*p['notA_wilson']['p']:.2f}% "
                f"(95% Wilson CI [{100*p['notA_wilson']['lo']:.2f}%, {100*p['notA_wilson']['hi']:.2f}%], L_notA > 0.25); "
                f"P_merge_silent_dissent {100*pm['notA_wilson']['p']:.2f}%, "
                f"P_strict_author {100*ps['notA_wilson']['p']:.2f}%, "
                f"top-22 principal-dissent audit sensitivity {100*top20['audited_sensitivity_principal_dissent_SCDB']['share_notA']:.2f}% "
                f"(n={top20['audited_sensitivity_principal_dissent_SCDB']['n_excl_2_partial_maj']}); "
                "qualified by Stopping Rule #3 showing 6/22 overlapping dissenting joinders blur A vs B among top-22 audited cases"
            ),
            "results/scdb_census_summary.json; results/top20_audit.json; results/headline_summary.json",
            "python3 -B replay.py --external-dir \"$EXTERNAL_DIR\" --scdb-only",
        ),
        (
            "C09",
            "Abstract; Sec 6.2; Table 5; Fig 3; Supp S5; Supp S9",
            "confirmatory",
            "Primary H5 (SCDB arm): Exact rational combinatorial binary and 3-valued conflict reduction under FarEnd (H5_scdb Supported) and two-factor census-driver decomposition",
            (
                f"Over all 241 valid N in {{5..9}} lineups (U_all_5_9, FarEnd, incl. {{v0}}): unweighted mean binary conflict "
                f"{h5['unweighted_mean_binary']['float']:.6f} (half threshold {h5['half_threshold_binary']['float']:.6f}) "
                f"drops {h5['scdb_reduction_pct']:.2f}% to SCDB-weighted {h5['scdb_weighted']['mean_binary']['float']:.6f} "
                f"(exact Fraction {h5['scdb_weighted']['mean_binary']['num']}/{h5['scdb_weighted']['mean_binary']['den']}); "
                f"3-valued unweighted {u_tri:.6f} drops {tri_red:.2f}% to SCDB-weighted {s_tri:.6f}; "
                f"holds across excl. {{v0}} ({h5['sensitivities']['U_all_5_9_far_nov0']['scdb_weighted']['mean_binary']['float']:.6f}), "
                f"U_9_all ({h5['sensitivities']['U_9_all_far_v0']['scdb_weighted']['mean_binary']['float']:.6f}), and "
                f"U_55 ({h5['sensitivities']['U_55_far_v0']['scdb_weighted']['mean_binary']['float']:.6f}, "
                f"reproducing {comb['U_55_far_v0']['sum_total_spaces']:,} spaces / {comb['U_55_far_v0']['sum_subset_defined']:,} subset-defined / "
                f"{comb['U_55_far_v0']['sum_binary_conflicts']:,} conflicts); "
                f"drivers: {sv2_cd['retained_zero_binary_conflict_count']}/241 retained records have c=0 "
                f"({sv2_cd['retained_zero_tri_divergence_count']}/241 zero 3-way divergence; top 8 lineups cover {top8}/241 = {100*top8/p['n_valid']:.1f}%); "
                f"Regime C share falls {sv2_cd['equal_mathematical_lineup_weight']['count_in_C']}/241 -> {sv2_cd['equal_retained_record_weight']['count_in_C']}/241 "
                f"and mean conditional on C falls {100*sv2_cd['equal_mathematical_lineup_weight']['mean_binary_given_C']['float']:.2f}% -> "
                f"{100*sv2_cd['equal_retained_record_weight']['mean_binary_given_C']['float']:.2f}%"
            ),
            "results/appellate_h2_h3_h5_h6.json; results/combinatorics.json; results/v_primary_census.csv; results/sensitivity_v2.json",
            "python3 -B replay.py --external-dir \"$EXTERNAL_DIR\" --scdb-only",
        ),
        (
            "C10",
            "Abstract; Sec 7.1; Table 6; Fig 4a",
            "confirmatory",
            "Appellate Marks corpus extraction and Stopping Rule #2 triggering NotJudged verdicts on H2, H3, H5_cite, and combined H5",
            (
                f"CAP F.2d ({ext['cap']['dedup_f2d_marks_opinions']}) + F.3d ({ext['cap']['dedup_f3d_marks_opinions']}) = "
                f"{ext['cap']['dedup_cap_marks_opinions']} deduplicated circuit lead-opinion Marks discussions "
                f"({ext['cap']['total_skipped_non_circuit_among_raw_candidates']} non-circuit candidates excluded); "
                f"CourtListener = {ext['courtlistener']['marks_discussion_full_1977_2026']} full (1977-2026), "
                f"{ext['courtlistener']['marks_discussion_post_cap_20190901_20260930']} post-CAP (2019-2026); "
                f"primary CAP W_1500 matched {cap_p['n_matched_opinions']} < 200 opinions (K={cap_p['n_distinct_leads']} leads) -> "
                f"H2={cap_p['H2_verdict']}, H3={cap_p['H3_verdict']}, H5_cite={h5['H5_cite_verdict']}, "
                f"H5_combined={h5['H5_combined_verdict']} "
                f"(raw CAP W_1500: A+B={100*cap_p['share_AB']:.2f}% [{100*cap_p['cluster_boot_AB']['lo']:.2f}%, {100*cap_p['cluster_boot_AB']['hi']:.2f}%], "
                f"C={100*cap_p['share_C']:.2f}% [{100*cap_p['cluster_boot_C']['lo']:.2f}%, {100*cap_p['cluster_boot_C']['hi']:.2f}%], "
                f"Top10={100*cap_p['concentration']['top10']:.2f}%, Gini={cap_p['concentration']['gini']:.4f}, "
                f"H5_cite={h5['cite_weighted']['mean_binary']['float']:.6f})"
            ),
            "results/extraction_audit.json; results/appellate_h2_h3_h5_h6.json; results/headline_summary.json",
            "python3 -B replay.py --external-dir \"$EXTERNAL_DIR\"",
        ),
        (
            "C11",
            "Sec 7.1; Table 6; Fig 4a",
            "confirmatory_sensitivity",
            "Prespecified secondary appellate frames passing n>=200 (CourtListener Full and CAP W_full) and proximity-window monotonicity",
            (
                f"CL Full (n={cl_f['n_matched_opinions']}, K={cl_f['n_distinct_leads']}): "
                f"A+B={100*cl_f['share_AB']:.1f}% [{100*cl_f['cluster_boot_AB']['lo']:.1f}%, {100*cl_f['cluster_boot_AB']['hi']:.1f}%], "
                f"C={100*cl_f['share_C']:.1f}% [{100*cl_f['cluster_boot_C']['lo']:.1f}%, {100*cl_f['cluster_boot_C']['hi']:.1f}%] "
                f"(H2 {cl_f['H2_verdict']}), Top10={100*cl_f['concentration']['top10']:.1f}%, Gini={cl_f['concentration']['gini']:.4f} "
                f"(H3 {cl_f['H3_verdict']} on Gini>0.70); "
                f"CAP W_full (n={cap_s['W_full']['n_matched_opinions']}, K={cap_s['W_full']['n_distinct_leads']}): "
                f"A+B={100*cap_s['W_full']['share_AB']:.1f}% [{100*cap_s['W_full']['cluster_boot_AB']['lo']:.1f}%, {100*cap_s['W_full']['cluster_boot_AB']['hi']:.1f}%], "
                f"C={100*cap_s['W_full']['share_C']:.1f}% [{100*cap_s['W_full']['cluster_boot_C']['lo']:.1f}%, {100*cap_s['W_full']['cluster_boot_C']['hi']:.1f}%] "
                f"(H2 {cap_s['W_full']['H2_verdict']}), Top10={100*cap_s['W_full']['concentration']['top10']:.1f}%, "
                f"Gini={cap_s['W_full']['concentration']['gini']:.4f} (H3 {cap_s['W_full']['H3_verdict']}); "
                f"window trend Regime C: W_full {100*cap_s['W_full']['share_C']:.1f}% -> W_1500 {100*cap_p['share_C']:.1f}% -> "
                f"W_1000 {100*cap_s['W_1000']['share_C']:.1f}% -> W_500 {100*cap_s['W_500']['share_C']:.1f}%"
            ),
            "results/appellate_h2_h3_h5_h6.json",
            "python3 -B replay.py --external-dir \"$EXTERNAL_DIR\"",
        ),
        (
            "C12",
            "Secs 7.2-7.3; Tables 6 and 8; Figs 3a and 4a; Supp S9",
            "exploratory",
            "Exploratory checks of citation exposure, exclusions and alternative bloc sizes at fixed weights",
            (
                f"In raw CAP W_1500, Gregg v. Georgia (428 U.S. 153, w=58.00, {gregg_share:.2f}%, "
                f"{expl['direct_gregg_169n15_proof']['cap_w1500_gregg_hits']} hits, Regime C1) and "
                f"Memoirs v. Massachusetts (383 U.S. 413, w=8.08, {memoirs_share:.2f}%, 13 hits, Regime C1) "
                f"account for {gregg_share + memoirs_share:.2f}% combined raw proximity exposure; "
                f"{expl['direct_gregg_169n15_proof']['verbatim_169_n15_count']}/{expl['direct_gregg_169n15_proof']['cap_w1500_gregg_hits']} "
                f"({100*expl['direct_gregg_169n15_proof']['verbatim_169_n15_share']:.1f}%) CAP Gregg records match a record-level "
                "pinpoint regex for 428 U.S. [153,] 169 n. 15 (does not verify lead-window placement or quotation boundaries); "
                f"exploratory removal excluding both yields A+B = {100*expl['CAP_W1500_excl_Gregg_Memoirs']['share_AB']:.2f}% "
                f"(CAP n={expl['CAP_W1500_excl_Gregg_Memoirs']['n_matched_opinions']}) / "
                f"{100*expl['CourtListener_full_excl_Gregg_Memoirs']['share_AB']:.2f}% "
                f"(CL n={expl['CourtListener_full_excl_Gregg_Memoirs']['n_matched_opinions']}), "
                f"C = {100*expl['CAP_W1500_excl_Gregg_Memoirs']['share_C']:.2f}% / {100*expl['CourtListener_full_excl_Gregg_Memoirs']['share_C']:.2f}%, "
                f"H5_cite = {expl['CAP_W1500_excl_Gregg_Memoirs']['H5_cite_binary_float']:.6f} (-{expl['CAP_W1500_excl_Gregg_Memoirs']['H5_cite_reduction_pct']:.1f}%) / "
                f"{expl['CourtListener_full_excl_Gregg_Memoirs']['H5_cite_binary_float']:.6f} (-{expl['CourtListener_full_excl_Gregg_Memoirs']['H5_cite_reduction_pct']:.1f}%)"
                ". Of 13 regime matches, "
                f"{sv2_sr['top22_exact_bloc_matches']} exact bloc-size matches, {sv2_sr['top22_same_regime_bloc_differences']} same-regime bloc-size differences in Gregg and Gardner. "
                "Post-hoc fixed-weight same-regime bloc-size sensitivity (preserving 9/22 and H5_cite=NotJudged): "
                f"Gregg only shifts census binary {100*sv2_sc['frozen_v1']['census_binary']['float']:.3f}% -> {100*sv2_sc['gregg_only']['census_binary']['float']:.3f}% "
                f"and CAP binary {100*sv2_sc['frozen_v1']['citation_binary']['float']:.3f}% -> {100*sv2_sc['gregg_only']['citation_binary']['float']:.3f}%; "
                f"Gardner only gives CAP binary {100*sv2_sc['gardner_only']['citation_binary']['float']:.3f}%; "
                f"both jointly give census {100*sv2_sc['both_alternatives']['census_binary']['float']:.3f}% / CAP {100*sv2_sc['both_alternatives']['citation_binary']['float']:.3f}%"
            ),
            "results/exploratory_boilerplate_diagnostic.json; results/appellate_h2_h3_h5_h6.json; results/sensitivity_v2.json; results/top20_audit.json; results/v_primary_census.csv",
            "python3 -B replay.py --external-dir \"$EXTERNAL_DIR\"",
        ),
        (
            "C13",
            "Abstract; Sec 7.3; Table 7; Fig 4b; Supp S3",
            "confirmatory",
            "Stopping Rule #3 triggered: AI-coded top-22 official U.S. Reports coalition audit (scoped strictly to the 22 audited decisions)",
            (
                f"A={top20['A']} audited (top 20 + 2 tied at w=3/2; exact Fraction ranking places Barnes #6 and Freeman #7 at 47/6; 0 unavailable): "
                f"{top20['status_breakdown']['MATCH']}/{top20['A']} REGIME MATCH ({100*top20['status_breakdown']['MATCH']/top20['A']:.1f}%), "
                f"{top20['discrepancies']}/{top20['A']} discrepancies ({100*top20['discrepancy_rate']:.2f}% > 20% threshold): "
                f"{top20['status_breakdown']['OVERLAPPING_JOINDER']}/{top20['A']} OVERLAPPING_JOINDER on D_hdr, "
                f"{top20['status_breakdown']['PARTIAL_MAJORITY']}/{top20['A']} PARTIAL_MAJORITY cases (Bakke, Lockett), "
                f"{top20['status_breakdown']['REGIME_MISMATCH']}/{top20['A']} REGIME_MISMATCH (Alameda Books); "
                "Stepwise CAP W_1500 regime-share sensitivity: "
                f"(1) excluding Bakke and Lockett (w={s1_tot:.2f}) drives the entire A+B shift "
                f"({100*cap_p['share_AB']:.2f}% -> {s1_ab:.2f}%; A {100*cap_p['regime_shares']['A']:.2f}% -> {s1_a:.2f}%, "
                f"B {100*cap_p['regime_shares']['B']:.2f}% -> {s1_b:.2f}%); "
                f"(2) reallocating the 6 overlapping-dissent cases leaves A+B invariant at {s1_ab:.2f}% while shifting "
                f"+{s2_a - s1_a:.2f}pp from B to A (A={s2_a:.2f}%, B={s2_b:.2f}%); "
                f"(3) applying the Alameda Books partial-dissent correction shifts -{s2_a - s3_a:.2f}pp back from A to B, "
                f"yielding final A={s3_a:.2f}%, B={s3_b:.2f}%, A+B={s3_ab:.2f}% "
                f"(SCDB sensitivity excl. Bakke/Lockett: n={top20['audited_sensitivity_principal_dissent_SCDB']['n_excl_2_partial_maj']}, "
                f"A+B {100*p['AB_wilson']['p']:.2f}% -> {100*top20['audited_sensitivity_principal_dissent_SCDB']['share_AB']:.2f}%)."
            ),
            "results/top20_audit.json; results/appellate_h2_h3_h5_h6.json; results/v_primary_census.csv",
            "python3 -B replay.py --external-dir \"$EXTERNAL_DIR\"",
        ),
        (
            "C14",
            "Sec 7.4; Fig 4b; Supp S4",
            "confirmatory",
            "Primary H6: Screen-detected partly-divided proximity-exposure share (Inconclusive) and AI-coded validation header samples",
            (
                f"Over U_H6 = {h6['screen_counts']['n_U_H6']:,} eligible CAP U.S. Reports decisions "
                f"(G_whole={h6['screen_counts']['n_G_whole']}, G_part_screen={h6['screen_counts']['n_G_part_screen']}), "
                f"primary L_H6_primary (n={h6['primary_W_1500']['n_matched_opinions']} matched CAP W_1500 opinions, "
                f"K={h6['primary_W_1500']['n_distinct_leads']} leads) yields G_part_screen share "
                f"{100*h6['primary_W_1500']['cluster_boot']['point']:.2f}% "
                f"(lead-cluster 95% CI [{100*h6['primary_W_1500']['cluster_boot']['lo']:.2f}%, {100*h6['primary_W_1500']['cluster_boot']['hi']:.2f}%], "
                f"straddling 15% -> {h6['primary_W_1500']['H6_verdict']}; "
                f"opinion-boot CI [{100*h6['primary_W_1500']['opinion_boot']['lo']:.2f}%, {100*h6['primary_W_1500']['opinion_boot']['hi']:.2f}%]; "
                f"CAP W_full {100*h6['sensitivities']['CAP_W_full']['cluster_boot']['point']:.2f}% "
                f"[{100*h6['sensitivities']['CAP_W_full']['cluster_boot']['lo']:.2f}%, {100*h6['sensitivities']['CAP_W_full']['cluster_boot']['hi']:.2f}%]; "
                f"CL full {100*h6['sensitivities']['CL_full_1977_2026']['cluster_boot']['point']:.2f}%); "
                f"AI-coded validation samples: {h6a['precision_audit']['true_positives']}/{h6a['precision_audit']['n_audited']} (100.0%) precision "
                f"and {h6a['false_negative_audit']['false_negatives']}/{h6a['false_negative_audit']['n_audited']} misses among audited negatives "
                f"from a pool of {h6['false_negative_audit_pool']['n_screen_negative_with_ge1_w1500_hit']} screen-negative W_1500 hits"
            ),
            "results/appellate_h2_h3_h5_h6.json; results/h6_audit.json; results/extraction_audit.json",
            "python3 -B replay.py --external-dir \"$EXTERNAL_DIR\"",
        ),
        (
            "C15",
            "Sec 4.3; Table 3; Supp S8",
            "exploratory",
            "Segregated Tier 3 retrospective diagnostic replay of 15 archived AI-coded splits (4-row counterfactual table; outcome-dependent coding rules out prospective accuracy or rule identification)",
            (
                f"Original archived readings ({t3['total_cases']} cases, {t3['n_splits']} splits, {t3['n_splits_in_V_primary']} in V_primary; "
                "both Unconstrained and MonotoneFarEnd): 15/15 certify FullVotes3=Deny, PlainRefusal=Deny, SharedAgreement=Open, "
                "Sep(Votes,Plain)=forcedAgree (M=[[]]), including n=14 Randall with Kennedy unknown; "
                "recoding the 3 winning blocs flagged by an earlier review of the AI-coded archive (n in {10, 14, 22}) flips Rapanos (n=10) to outcome ambiguity on "
                "FullVotes3/PlainRefusal/SharedAgreement (M=[[0]]), while Randall (n=14) and Soto-Lopez (n=22) remain certified Deny on "
                "FullVotes3/PlainRefusal (M=[[]]) and flip only SharedAgreement to ambiguous (M=[[1,2]] and [[0]]); "
                "counterfactual masking of dissenting readings keeps 15/15 certified Deny under FarEnd vs 15/15 ambiguous under Unconstrained (PlainRefusal 15 Deny, SharedAgreement 15 Open); "
                "recorded direction is opposite in 14 splits and same in sample 10; retrospective outcome-dependent coding rules out prospective accuracy or rule-identification claims"
            ),
            "results/certifier_eval.json; results/sensitivity_v2.json",
            "python3 -B replay.py --no-external",
        ),
        (
            "C16",
            "Paper Pipeline",
            "reproducibility",
            "All generated manuscript macros, vector figures, supplement tables, and claims.csv rows are deterministically generated from archived results and extensions and verified by raw-byte equality",
            "7 generated UTF-8 paper asset files (including 22-row claims.csv) verified via exact raw-byte equality under --verify, failing closed if any file is absent or modified, with all claims.csv source_file paths verified on disk (checks numerical synchronization with saved outputs, not prose validity)",
            "paper/build_paper_assets.py; paper/claims.csv; paper/generated_macros.tex; results/v_primary_census.csv; results/sensitivity_v2.json",
            "python3 -B paper/build_paper_assets.py --verify",
        ),
    ]

    diagnostic = json.loads((STUDY_DIR / 'extensions/diagnostics.json').read_text())
    z,b,g = diagnostic['pinpoints'],diagnostic['baselines'],diagnostic['groups']
    verify_ext = 'python3 -B replay.py --external-dir DIR --cap-only'
    origin = 'extensions/diagnostics.py; extensions/diagnostics.json'
    rows = [list(x) for x in rows]
    for row in rows:
        if row[0] in {'C02','C07','C08','C13'}:
            row[1] = row[1].replace('Abstract; ','')
    rows.extend([
        ['C17','Sec 4.2','formal_lean','Stipulated Davis illustration',
         'Two rows nest the concurrence. Adding the third creates crossing. The rival plurality reading restores nesting. Six checked outputs.','lean/Davis.lean; lean/PartialCertifier.lean','python3 -B check_archive.py'],
        ['C18','Abstract; Sec 6.3; Supp S10A','exploratory','Winner-mask count and alternative weighting',
         ' / '.join(f"{k} {v['count']} units {v['binary']['percent']}% binary" for k,v in b.items()),origin,verify_ext],
        ['C19','Abstract; Sec 7.3; Supp S10B','exploratory','Side-specific agreement links with primary weights',
         ' / '.join(f"{k} changed {len(g[k]['changed'])} cases. Census {g[k]['census_binary']['percent']}% and proximity {g[k]['proximity_binary']['percent']}% binary" for k in ['primary','coauthor','all_dissent']),origin,verify_ext],
        ['C20','Sec 7.2; Supp S10C','exploratory','Local pinpoint and explicit attribution masking',
         f"{z['local']} local, {z['explicit_quoting']} explicit, {z['removed_by_mask']} links removed by masking. Binary {z['mask_quoting']['binary']['percent']}% masked and {z['omit_local_gregg_links']['binary']['percent']}% by omission",origin+'; extensions/gregg_links.json',verify_ext]
    ])

    extra = json.loads((STUDY_DIR / "extensions/robustness.json").read_text())
    rates = extra["single_deletions"]
    others = [v["binary"]["percent"] for k, v in rates.items() if k != "1975-173"]
    source = "extensions/robustness.json; extensions/diagnostics.py; extensions/offline.py"
    rows.extend([
        ["C21", "Sec 7.3; Supp S11A", "exploratory", "Delete one precedent and relink",
         f"Gregg {rates['1975-173']['binary']['percent']:.2f}%, other {len(others)} deletions "
         f"{min(others):.2f}% to {max(others):.2f}%", source, verify_ext],
        ["C22", "Sec 7.3; Supp S11B-C", "exploratory", "Positive overlap witnesses and label sensitivity",
         f"{len(extra['dissent_witnesses'])} cases with explicit overlapping dissent evidence "
         f"among {top20['A']}. Five would suffice for the audit threshold. No human accuracy estimate.",
         source + "; results/top20_headers_raw.json", verify_ext],
    ])

    buf = io.StringIO()
    writer = csv.writer(buf, lineterminator="\n")
    writer.writerow(
        [
            "claim_id",
            "location",
            "status",
            "claim_summary",
            "reported_value",
            "source_file",
            "verification_command",
        ]
    )
    for row in rows:
        writer.writerow(row)
    return buf.getvalue()


def verify_claims_csv() -> None:
    claims_path = PAPER_DIR / "claims.csv"
    assert claims_path.exists(), f"Missing required claims.csv at {claims_path}"
    with claims_path.open("r", encoding="utf-8", newline="") as f:
        reader = csv.DictReader(f)
        expected_cols = [
            "claim_id",
            "location",
            "status",
            "claim_summary",
            "reported_value",
            "source_file",
            "verification_command",
        ]
        assert reader.fieldnames == expected_cols, f"Bad claims.csv header: {reader.fieldnames}"
        rows = list(reader)
        assert len(rows) == 22, f"Expected 22 claims, found {len(rows)}"
        for row in rows:
            for sf in [x.strip() for x in row["source_file"].split(";") if x.strip()]:
                p = STUDY_DIR / sf
                assert p.exists(), f"Missing source_file in claims.csv ({row['claim_id']}): {sf}"


def main() -> int:
    if not __debug__:
        raise SystemExit("Enable Python assertions to verify paper inputs.")
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true", help="Verify generated files match disk byte-for-byte")
    args = parser.parse_args()

    with (RESULTS_DIR / "v_primary_census.csv").open("r", encoding="utf-8", newline="") as f:
        v_primary_rows = list(csv.DictReader(f))

    data = {
        "lean": load_json("lean_audit.json"),
        "scdb": load_json("scdb_census_summary.json"),
        "scdb_audit": load_json("scdb_audit.json"),
        "anomalies": load_json("anomalies.json"),
        "extraction_audit": load_json("extraction_audit.json"),
        "appellate": load_json("appellate_h2_h3_h5_h6.json"),
        "exploratory": load_json("exploratory_boilerplate_diagnostic.json"),
        "top20": load_json("top20_audit.json"),
        "h6_audit": load_json("h6_audit.json"),
        "certifier": load_json("certifier_eval.json"),
        "combinatorics": load_json("combinatorics.json"),
        "sensitivity_v2": load_json("sensitivity_v2.json"),
        "v_primary_rows": v_primary_rows,
    }

    outputs = {
        PAPER_DIR / "generated_macros.tex": build_macros(data),
        PAPER_DIR / "fig_regimes.tex": build_fig_regimes(data),
        PAPER_DIR / "fig_combinatorics_h5.tex": build_fig_combinatorics(data),
        PAPER_DIR / "fig_appellate_windows.tex": build_fig_appellate(data),
        PAPER_DIR / "fig_certifier_arch.tex": build_fig_certifier(data),
        PAPER_DIR / "generated_tables_supp.tex": build_supp_tables(data),
        PAPER_DIR / "claims.csv": build_claims_csv(data),
    }

    PAPER_DIR.mkdir(parents=True, exist_ok=True)
    if args.verify:
        mismatches = []
        for path, content in outputs.items():
            expected_bytes = content.encode("utf-8")
            if not path.exists() or path.read_bytes() != expected_bytes:
                mismatches.append(path.name)
        verify_claims_csv()
        if mismatches:
            print(f"MISMATCH in generated paper assets: {mismatches}", file=sys.stderr)
            return 1
        print(f"OK: {len(outputs)} generated paper assets (including claims.csv) verified via raw-byte equality.")
        return 0

    for path, content in outputs.items():
        path.write_bytes(content.encode("utf-8"))
    verify_claims_csv()
    print(f"Generated {len(outputs)} paper asset files (including claims.csv) in {PAPER_DIR}.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
