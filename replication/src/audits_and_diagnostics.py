"""Deterministic audit records (Top-20 Official U.S. Reports, H6 Precision/FN) & exploratory boilerplate diagnostic.

Preserves all pre-frozen Stage 1 primary verdicts (`H1`-`H6`) completely untouched while:
1. Recording the itemized AI-coded header audit (`A=22`) per PROTOCOL.md §2.5
   and computing audited-regime sensitivity tables;
2. Recording the itemized H6 top-10 precision (10/10) and 20-case seeded false-negative (0/20) audits;
3. Computing the explicitly labeled EXPLORATORY post-audit boilerplate diagnostic quantifying
   how Marks's own embedded quotation of Gregg (428 U.S. 153, 169 n.15) and Memoirs (383 U.S. 413)
   can contribute to automated citation counts.
"""
from __future__ import annotations

from collections import Counter
import json
from pathlib import Path
import re
from typing import Any
import zipfile

from appellate_citations import evaluate_h2_h3_for_frame, evaluate_h5_exact, link_opinions_to_universe

# Fixed AI-coded U.S. Reports header audit for all A=22 top-ranked V_primary decisions
# (PROTOCOL.md §2.5: strict disjoint full-joinder partition; PARTIAL_MAJORITY and OVERLAPPING_JOINDER
# are conservatively counted as discrepancies in `discrepancies / A > 0.20`).
TOP20_OFFICIAL_AUDIT_RECORDS: list[dict[str, Any]] = [
    {
        "rank": 1, "caseId": "1975-173", "usCite": "428 U.S. 153", "caseName": "Gregg v. Georgia",
        "P_primary_S": [3, 1, 1, 1, 1], "P_primary_D": [1, 1], "P_primary_regime": "C", "P_primary_sub_regime": "C1",
        "official_S": [3, 3, 1], "official_D": [1, 1], "audit_status": "MATCH",
        "audited_regime": "C", "audited_sub_regime": "C1", "discrepancy": False,
        "principal_dissent_regime": "C",
        "note": "Burger and Rehnquist join White. Both links appear in SCDB. The primary rule omits them. Grouping the three keeps C1.",
    },
    {
        "rank": 2, "caseId": "2007-044", "usCite": "553 U.S. 507", "caseName": "United States v. Santos",
        "P_primary_S": [4, 1], "P_primary_D": [2, 1, 1], "P_primary_regime": "B", "P_primary_sub_regime": "B",
        "official_S": None, "official_D": None, "audit_status": "OVERLAPPING_JOINDER",
        "audited_regime": "UNRESOLVABLE", "audited_sub_regime": "OVERLAPPING_JOINDER", "discrepancy": True,
        "principal_dissent_regime": "A",
        "note": "Breyer joined Alito's 4-Justice dissent in full AND wrote a separate dissent (also Thomas joined Scalia except Part IV). Disjoint allocations span Regime A (principal dissent D=[4]) vs. Regime B (D=[3,1]).",
    },
    {
        "rank": 3, "caseId": "2003-087", "usCite": "542 U.S. 600", "caseName": "Missouri v. Seibert",
        "P_primary_S": [4, 1], "P_primary_D": [4], "P_primary_regime": "A", "P_primary_sub_regime": "A",
        "official_S": [4, 1], "official_D": [4], "audit_status": "MATCH",
        "audited_regime": "A", "audited_sub_regime": "A", "discrepancy": False,
        "principal_dissent_regime": "A",
        "note": "Souter plurality (4, Breyer also filed regular concurrence joining in full), Kennedy concurring in judgment (1), O'Connor united dissent (4). Exact match.",
    },
    {
        "rank": 4, "caseId": "2001-044", "usCite": "535 U.S. 425", "caseName": "City of Los Angeles v. Alameda Books, Inc.",
        "P_primary_S": [4, 1], "P_primary_D": [4], "P_primary_regime": "A", "P_primary_sub_regime": "A",
        "official_S": [4, 1], "official_D": [3, 1], "audit_status": "REGIME_MISMATCH",
        "audited_regime": "B", "audited_sub_regime": "B", "discrepancy": True,
        "principal_dissent_regime": "B",
        "note": "O'Connor plurality (4, Scalia regular concurrence), Kennedy concurring in judgment (1); on dissent, Souter joined in full by Stevens & Ginsburg (3) while Breyer joined ONLY Part II -> strict full-joinder gives D=[3,1] (Regime B vs P_primary A).",
    },
    {
        "rank": 5, "caseId": "1965-068", "usCite": "383 U.S. 413", "caseName": "Memoirs v. Massachusetts",
        "P_primary_S": [3, 1, 1, 1], "P_primary_D": [1, 1, 1], "P_primary_regime": "C", "P_primary_sub_regime": "C1",
        "official_S": [3, 1, 1, 1], "official_D": [1, 1, 1], "audit_status": "MATCH",
        "audited_regime": "C", "audited_sub_regime": "C1", "discrepancy": False,
        "principal_dissent_regime": "C",
        "note": "Brennan/Warren/Fortas (3), Douglas (1), Black (1), Stewart (1); separate dissents by Clark, Harlan, White (1,1,1). Exact match.",
    },
    {
        "rank": 6, "caseId": "1990-117", "usCite": "501 U.S. 560", "caseName": "Barnes v. Glen Theatre, Inc.",
        "P_primary_S": [3, 1, 1], "P_primary_D": [4], "P_primary_regime": "A", "P_primary_sub_regime": "A",
        "official_S": [3, 1, 1], "official_D": [4], "audit_status": "MATCH",
        "audited_regime": "A", "audited_sub_regime": "A", "discrepancy": False,
        "principal_dissent_regime": "A",
        "note": "Rehnquist plurality (3), Scalia concurring in judgment (1), Souter concurring in judgment (1), White united dissent (4). Exact match. (Tied at exact weight 47/6 with Freeman; precedes Freeman by usCite 501 U.S. 560 < 564 U.S. 522.)",
    },
    {
        "rank": 7, "caseId": "2010-078", "usCite": "564 U.S. 522", "caseName": "Freeman v. United States",
        "P_primary_S": [4, 1], "P_primary_D": [4], "P_primary_regime": "A", "P_primary_sub_regime": "A",
        "official_S": [4, 1], "official_D": [4], "audit_status": "MATCH",
        "audited_regime": "A", "audited_sub_regime": "A", "discrepancy": False,
        "principal_dissent_regime": "A",
        "note": "Kennedy plurality (4), Sotomayor concurring in judgment (1), Roberts united dissent (4). Exact match. (Tied at exact weight 47/6 with Barnes.)",
    },
    {
        "rank": 8, "caseId": "2001-058", "usCite": "536 U.S. 24", "caseName": "McKune v. Lile",
        "P_primary_S": [4, 1], "P_primary_D": [4], "P_primary_regime": "A", "P_primary_sub_regime": "A",
        "official_S": [4, 1], "official_D": [4], "audit_status": "MATCH",
        "audited_regime": "A", "audited_sub_regime": "A", "discrepancy": False,
        "principal_dissent_regime": "A",
        "note": "Kennedy plurality (4), O'Connor concurring in judgment (1), Stevens united dissent (4). Exact match.",
    },
    {
        "rank": 9, "caseId": "1999-087", "usCite": "530 U.S. 793", "caseName": "Mitchell v. Helms",
        "P_primary_S": [4, 2], "P_primary_D": [3], "P_primary_regime": "A", "P_primary_sub_regime": "A",
        "official_S": [4, 2], "official_D": [3], "audit_status": "MATCH",
        "audited_regime": "A", "audited_sub_regime": "A", "discrepancy": False,
        "principal_dissent_regime": "A",
        "note": "Thomas plurality (4), O'Connor/Breyer concurring in judgment (2), Souter united dissent (3). Exact match.",
    },
    {
        "rank": 10, "caseId": "1997-096", "usCite": "524 U.S. 498", "caseName": "Eastern Enterprises v. Apfel",
        "P_primary_S": [4, 1], "P_primary_D": [3, 1], "P_primary_regime": "B", "P_primary_sub_regime": "B",
        "official_S": None, "official_D": None, "audit_status": "OVERLAPPING_JOINDER",
        "audited_regime": "UNRESOLVABLE", "audited_sub_regime": "OVERLAPPING_JOINDER", "discrepancy": True,
        "principal_dissent_regime": "A",
        "note": "All 4 dissenters (Stevens, Souter, Ginsburg, Breyer) joined BOTH Stevens's dissent AND Breyer's dissent in full -> overlapping dissenting joinders (spans Regime A united dissent vs. B).",
    },
    {
        "rank": 11, "caseId": "2005-069", "usCite": "547 U.S. 715", "caseName": "Rapanos v. United States",
        "P_primary_S": [4, 1], "P_primary_D": [4], "P_primary_regime": "A", "P_primary_sub_regime": "A",
        "official_S": None, "official_D": None, "audit_status": "OVERLAPPING_JOINDER",
        "audited_regime": "UNRESOLVABLE", "audited_sub_regime": "OVERLAPPING_JOINDER", "discrepancy": True,
        "principal_dissent_regime": "A",
        "note": "Breyer joined Stevens's 4-Justice dissent in full AND wrote a separate dissent (also Roberts filed regular concurrence joining Scalia in full). Spans Regime A (principal dissent D=[4]) vs. B.",
    },
    {
        "rank": 12, "caseId": "1977-147", "usCite": "438 U.S. 265", "caseName": "Regents of Univ. of Cal. v. Bakke",
        "P_primary_S": [4, 1], "P_primary_D": [1, 1, 1, 1], "P_primary_regime": "B", "P_primary_sub_regime": "B",
        "official_S": None, "official_D": None, "audit_status": "PARTIAL_MAJORITY",
        "audited_regime": "PARTIAL_MAJORITY", "audited_sub_regime": "PARTIAL_MAJORITY", "discrepancy": True,
        "principal_dissent_regime": "PARTIAL_MAJORITY",
        "note": "Powell and four others agreed on Parts I and V-C. A whole-case partition obscures those majorities.",
    },
    {
        "rank": 13, "caseId": "1993-017", "usCite": "510 U.S. 266", "caseName": "Albright v. Oliver",
        "P_primary_S": [4, 2, 1], "P_primary_D": [2], "P_primary_regime": "C", "P_primary_sub_regime": "C1",
        "official_S": [4, 2, 1], "official_D": [2], "audit_status": "MATCH",
        "audited_regime": "C", "audited_sub_regime": "C1", "discrepancy": False,
        "principal_dissent_regime": "C",
        "note": "Rehnquist plurality (4, Scalia & Ginsburg regular concurrences), Kennedy/Thomas concurring in judgment (2), Souter concurring in judgment (1), Stevens/Blackmun dissent (2). Exact match.",
    },
    {
        "rank": 14, "caseId": "2004-075", "usCite": "545 U.S. 677", "caseName": "Van Orden v. Perry",
        "P_primary_S": [4, 1], "P_primary_D": [2, 1, 1], "P_primary_regime": "B", "P_primary_sub_regime": "B",
        "official_S": None, "official_D": None, "audit_status": "OVERLAPPING_JOINDER",
        "audited_regime": "UNRESOLVABLE", "audited_sub_regime": "OVERLAPPING_JOINDER", "discrepancy": True,
        "principal_dissent_regime": "B",
        "note": "Stevens and Ginsburg joined BOTH Stevens's dissent AND Souter's dissent in full (while O'Connor wrote separately). Regime is invariant (always Regime B since O'Connor did not join Souter/Stevens in full), conservatively counted as discrepancy under §2.5.",
    },
    {
        "rank": 15, "caseId": "2010-082", "usCite": "564 U.S. 873", "caseName": "J. McIntyre Machinery, Ltd. v. Nicastro",
        "P_primary_S": [4, 2], "P_primary_D": [3], "P_primary_regime": "A", "P_primary_sub_regime": "A",
        "official_S": [4, 2], "official_D": [3], "audit_status": "MATCH",
        "audited_regime": "A", "audited_sub_regime": "A", "discrepancy": False,
        "principal_dissent_regime": "A",
        "note": "Kennedy plurality (4), Breyer/Alito concurring in judgment (2), Ginsburg united dissent (3). Exact match.",
    },
    {
        "rank": 16, "caseId": "1971-155", "usCite": "407 U.S. 493", "caseName": "Peters v. Kiff",
        "P_primary_S": [3, 3], "P_primary_D": [3], "P_primary_regime": "A", "P_primary_sub_regime": "A",
        "official_S": [3, 3], "official_D": [3], "audit_status": "MATCH",
        "audited_regime": "A", "audited_sub_regime": "A", "discrepancy": False,
        "principal_dissent_regime": "A",
        "note": "Marshall plurality (3), White/Brennan/Powell concurring in judgment (3), Burger united dissent (3). Exact match.",
    },
    {
        "rank": 17, "caseId": "1976-071", "usCite": "430 U.S. 349", "caseName": "Gardner v. Florida",
        "P_primary_S": [3, 1, 1, 1, 1, 1], "P_primary_D": [1], "P_primary_regime": "C", "P_primary_sub_regime": "C1",
        "official_S": [3, 1, 1, 1, 1], "official_D": [1, 1], "audit_status": "MATCH",
        "audited_regime": "C", "audited_sub_regime": "C1", "discrepancy": False,
        "principal_dissent_regime": "C",
        "note": "Brennan favored vacatur but opposed part of the remand. SCDB includes both Brennan and Marshall on the judgment side. The header alternative moves Marshall alone, following his dissent label. Both partitions are C1.",
    },
    {
        "rank": 18, "caseId": "2002-080", "usCite": "539 U.S. 444", "caseName": "Green Tree Financial Corp. v. Bazzle",
        "P_primary_S": [4, 1], "P_primary_D": [3, 1], "P_primary_regime": "B", "P_primary_sub_regime": "B",
        "official_S": [4, 1], "official_D": [3, 1], "audit_status": "MATCH",
        "audited_regime": "B", "audited_sub_regime": "B", "discrepancy": False,
        "principal_dissent_regime": "B",
        "note": "Breyer plurality (4), Stevens concurring in judgment & dissenting in part (1), Rehnquist/O'Connor/Kennedy dissent (3), Thomas dissent (1). Exact match.",
    },
    {
        "rank": 19, "caseId": "2005-081", "usCite": "548 U.S. 230", "caseName": "Randall v. Sorrell",
        "P_primary_S": [2, 2, 1, 1], "P_primary_D": [2, 1], "P_primary_regime": "C", "P_primary_sub_regime": "C1",
        "official_S": [2, 2, 1, 1], "official_D": [2, 1], "audit_status": "MATCH",
        "audited_regime": "C", "audited_sub_regime": "C1", "discrepancy": False,
        "principal_dissent_regime": "C",
        "note": "Breyer/Roberts (2, Alito partial join except Parts II-B-1/2 -> 1), Thomas/Scalia (2), Kennedy (1); Souter/Ginsburg dissent (2, Stevens partial join Parts II/III + own dissent -> 1). Exact match.",
    },
    {
        "rank": 20, "caseId": "1975-158", "usCite": "427 U.S. 347", "caseName": "Elrod v. Burns",
        "P_primary_S": [3, 2], "P_primary_D": [2, 1], "P_primary_regime": "D", "P_primary_sub_regime": "D2",
        "official_S": None, "official_D": None, "audit_status": "OVERLAPPING_JOINDER",
        "audited_regime": "UNRESOLVABLE", "audited_sub_regime": "OVERLAPPING_JOINDER", "discrepancy": True,
        "principal_dissent_regime": "D",
        "note": "N=8 (Stevens recused). S=[3,2]; Burger joined Powell's 3-Justice dissent in full AND wrote a separate dissent. Regime is invariant (always Regime D2 regardless of D partition), conservatively counted as discrepancy under §2.5.",
    },
    {
        "rank": 21, "caseId": "1977-153", "usCite": "438 U.S. 586", "caseName": "Lockett v. Ohio",
        "P_primary_S": [4, 1, 1, 1], "P_primary_D": [1], "P_primary_regime": "C", "P_primary_sub_regime": "C1",
        "official_S": None, "official_D": None, "audit_status": "PARTIAL_MAJORITY",
        "audited_regime": "PARTIAL_MAJORITY", "audited_sub_regime": "PARTIAL_MAJORITY", "discrepancy": True,
        "principal_dissent_regime": "PARTIAL_MAJORITY",
        "note": "Burger and six others agreed on Parts I and II. The protocol flags the partial majority within a type-7 decision.",
    },
    {
        "rank": 22, "caseId": "1985-136", "usCite": "477 U.S. 561", "caseName": "City of Riverside v. Rivera",
        "P_primary_S": [4, 1], "P_primary_D": [3, 1], "P_primary_regime": "B", "P_primary_sub_regime": "B",
        "official_S": None, "official_D": None, "audit_status": "OVERLAPPING_JOINDER",
        "audited_regime": "UNRESOLVABLE", "audited_sub_regime": "OVERLAPPING_JOINDER", "discrepancy": True,
        "principal_dissent_regime": "A",
        "note": "Burger joined Rehnquist's 4-Justice dissent in full AND wrote a separate dissent. Disjoint allocations span Regime A (principal dissent D=[4]) vs. Regime B (D=[3,1]).",
    },
]

H6_PRECISION_AUDIT_RECORDS: list[dict[str, Any]] = [
    {"rank": 1, "caseId": "1991-117", "usCite": "505 U.S. 833", "caseName": "Planned Parenthood v. Casey", "true_partly_divided": True, "basis": "Opinion of the Court Parts I,II,III,V-A,V-C,VI; plurality Parts IV,V-B,V-D,V-E."},
    {"rank": 2, "caseId": "1999-044", "usCite": "529 U.S. 277", "caseName": "City of Erie v. Pap's A.M.", "true_partly_divided": True, "basis": "Opinion of the Court Parts I-II (5); plurality Parts III-IV (4)."},
    {"rank": 3, "caseId": "1990-128", "usCite": "501 U.S. 957", "caseName": "Harmelin v. Michigan", "true_partly_divided": True, "basis": "Opinion of the Court Part IV (5); Scalia/Rehnquist Parts I-III (2) + Kennedy concurrence in judgment (3)."},
    {"rank": 4, "caseId": "1999-048", "usCite": "529 U.S. 362", "caseName": "Williams v. Taylor", "true_partly_divided": True, "basis": "Split Opinion of the Court (Stevens Parts I,III,IV; O'Connor Part II) + plurality Parts II,V."},
    {"rank": 5, "caseId": "1989-016", "usCite": "493 U.S. 215", "caseName": "FW/PBS, Inc. v. Dallas", "true_partly_divided": True, "basis": "Opinion of the Court Parts I,III,IV; plurality Part II (3)."},
    {"rank": 6, "caseId": "1997-046", "usCite": "523 U.S. 272", "caseName": "Ohio Adult Parole Authority v. Woodard", "true_partly_divided": True, "basis": "Opinion of the Court Parts I,III; plurality Part II (4)."},
    {"rank": 7, "caseId": "1988-145", "usCite": "492 U.S. 302", "caseName": "Penry v. Lynaugh", "true_partly_divided": True, "basis": "Opinion of the Court except Part IV-C; solo opinion Part IV-C."},
    {"rank": 8, "caseId": "1988-026", "usCite": "488 U.S. 469", "caseName": "City of Richmond v. J.A. Croson Co.", "true_partly_divided": True, "basis": "Opinion of the Court Parts I,III-B,IV; plurality Parts II,III-A,V."},
    {"rank": 9, "caseId": "1988-041", "usCite": "489 U.S. 288", "caseName": "Teague v. Lane", "true_partly_divided": True, "basis": "Opinion of the Court Parts I-III; plurality Parts IV-V (4)."},
    {"rank": 10, "caseId": "1998-070", "usCite": "527 U.S. 116", "caseName": "Lilly v. Virginia", "true_partly_divided": True, "basis": "Opinion of the Court Parts I,II,VI; plurality Parts III-V (4)."},
]

H6_FN_AUDIT_RECORDS: list[dict[str, Any]] = [
    {"caseId": "1967-121", "usCite": "391 U.S. 123", "caseName": "Bruton v. United States", "missed_partly_divided": False, "basis": "Full opinion of the Court (Brennan)."},
    {"caseId": "2009-049", "usCite": "560 U.S. 48", "caseName": "Graham v. Florida", "missed_partly_divided": False, "basis": "Full 5-Justice opinion of the Court (Kennedy)."},
    {"caseId": "1980-084", "usCite": "451 U.S. 430", "caseName": "Bullington v. Missouri", "missed_partly_divided": False, "basis": "Full 5-Justice opinion of the Court (Blackmun)."},
    {"caseId": "2001-070", "usCite": "536 U.S. 304", "caseName": "Atkins v. Virginia", "missed_partly_divided": False, "basis": "Full 6-Justice opinion of the Court (Stevens)."},
    {"caseId": "1994-091", "usCite": "515 U.S. 819", "caseName": "Rosenberger v. Rector", "missed_partly_divided": False, "basis": "Full 5-Justice opinion of the Court (Kennedy)."},
    {"caseId": "1983-154", "usCite": "468 U.S. 339", "caseName": "Hobby v. United States", "missed_partly_divided": False, "basis": "Full 6-Justice opinion of the Court (Burger)."},
    {"caseId": "1987-019", "usCite": "484 U.S. 260", "caseName": "Hazelwood School Dist. v. Kuhlmeier", "missed_partly_divided": False, "basis": "Full 5-Justice opinion of the Court (White)."},
    {"caseId": "1984-092", "usCite": "471 U.S. 409", "caseName": "Tennessee v. Street", "missed_partly_divided": False, "basis": "Unanimous 8-0 opinion of the Court (Burger)."},
    {"caseId": "1975-169", "usCite": "428 U.S. 1", "caseName": "Usery v. Turner Elkhorn Mining Co.", "missed_partly_divided": False, "basis": "Marshall wrote for the Court. The set of joining Justices varies by part."},
    {"caseId": "1953-069", "usCite": "347 U.S. 483", "caseName": "Brown v. Board of Education", "missed_partly_divided": False, "basis": "Unanimous 9-0 opinion of the Court (Warren)."},
    {"caseId": "1976-155", "usCite": "432 U.S. 464", "caseName": "Maher v. Roe", "missed_partly_divided": False, "basis": "Full 6-Justice opinion of the Court (Powell)."},
    {"caseId": "1990-125", "usCite": "501 U.S. 808", "caseName": "Payne v. Tennessee", "missed_partly_divided": False, "basis": "Full 6-Justice opinion of the Court (Rehnquist)."},
    {"caseId": "1993-084", "usCite": "512 U.S. 477", "caseName": "Heck v. Humphrey", "missed_partly_divided": False, "basis": "Full 5-Justice opinion of the Court (Scalia)."},
    {"caseId": "1970-055", "usCite": "401 U.S. 402", "caseName": "Citizens to Preserve Overton Park v. Volpe", "missed_partly_divided": False, "basis": "Full 6-Justice opinion of the Court (Marshall)."},
    {"caseId": "1946-049", "usCite": "330 U.S. 1", "caseName": "Everson v. Board of Education", "missed_partly_divided": False, "basis": "Full 5-Justice opinion of the Court (Black)."},
    {"caseId": "1985-073", "usCite": "476 U.S. 1", "caseName": "Skipper v. South Carolina", "missed_partly_divided": False, "basis": "Full 6-Justice opinion of the Court (White)."},
    {"caseId": "2002-009", "usCite": "537 U.S. 79", "caseName": "Howsam v. Dean Witter Reynolds, Inc.", "missed_partly_divided": False, "basis": "Full 7-Justice opinion of the Court (Breyer)."},
    {"caseId": "1972-015", "usCite": "409 U.S. 109", "caseName": "California v. LaRue", "missed_partly_divided": False, "basis": "Full 6-Justice opinion of the Court (Rehnquist)."},
    {"caseId": "1964-046", "usCite": "380 U.S. 51", "caseName": "Freedman v. Maryland", "missed_partly_divided": False, "basis": "Full opinion of the Court (Brennan)."},
    {"caseId": "2002-029", "usCite": "538 U.S. 63", "caseName": "Lockyer v. Andrade", "missed_partly_divided": False, "basis": "Full 5-Justice opinion of the Court (O'Connor)."},
]


def build_top20_audit_summary(
    top20_raw: dict[str, Any],
    cap_lead_weights: dict[str, float],
    v_primary_by_id: dict[str, dict[str, Any]],
) -> dict[str, Any]:
    """Verify audit table covers exact Top-A IDs and compute stopping rule + audited-regime sensitivity."""
    raw_ids = [e["caseId"] for e in top20_raw["entries"]]
    aud_ids = [r["caseId"] for r in TOP20_OFFICIAL_AUDIT_RECORDS]
    assert raw_ids == aud_ids, f"Top-20 audit ID mismatch: {raw_ids} vs {aud_ids}"

    a_cnt = len(TOP20_OFFICIAL_AUDIT_RECORDS)
    disc_cnt = sum(1 for r in TOP20_OFFICIAL_AUDIT_RECORDS if r["discrepancy"])
    disc_rate = disc_cnt / a_cnt if a_cnt else 1.0
    status_counts = Counter(r["audit_status"] for r in TOP20_OFFICIAL_AUDIT_RECORDS)
    stopping_triggered = (a_cnt == 0) or (disc_rate > 0.20)

    # Audited-regime sensitivity over CAP W_1500:
    # (1) Principal-dissent allocation on the A=22 audited cases (dropping 2 PARTIAL_MAJORITY cases Bakke & Lockett)
    aud_by_id = {r["caseId"]: r for r in TOP20_OFFICIAL_AUDIT_RECORDS}
    sens_principal = Counter()
    sens_principal_tot = 0.0
    for cid, w in cap_lead_weights.items():
        if cid in aud_by_id:
            pr = aud_by_id[cid]["principal_dissent_regime"]
            if pr == "PARTIAL_MAJORITY":
                continue
            sens_principal[pr] += w
            sens_principal_tot += w
        else:
            sens_principal[v_primary_by_id[cid]["regime"]] += w
            sens_principal_tot += w

    # (2) SCDB V_primary sensitivity applying the A=22 principal-dissent audit overrides (dropping Bakke & Lockett)
    scdb_aud_counts = Counter()
    for cid, rec in v_primary_by_id.items():
        if cid in aud_by_id:
            pr = aud_by_id[cid]["principal_dissent_regime"]
            if pr == "PARTIAL_MAJORITY":
                continue
            scdb_aud_counts[pr] += 1
        else:
            scdb_aud_counts[rec["regime"]] += 1
    scdb_aud_n = sum(scdb_aud_counts.values())

    return {
        "A": a_cnt,
        "discrepancies": disc_cnt,
        "discrepancy_rate": disc_rate,
        "stopping_rule_threshold": 0.20,
        "stopping_rule_triggered": stopping_triggered,
        "status_breakdown": dict(sorted(status_counts.items())),
        "overlapping_dissent_count": status_counts.get("OVERLAPPING_JOINDER", 0),
        "partial_majority_count": status_counts.get("PARTIAL_MAJORITY", 0),
        "regime_mismatch_count": status_counts.get("REGIME_MISMATCH", 0),
        "audited_sensitivity_principal_dissent_CAP_W1500": {
            "total_weight_excl_2_partial_maj": sens_principal_tot,
            "regime_shares": {k: sens_principal.get(k, 0.0) / sens_principal_tot for k in ("A", "B", "C", "D")},
            "share_AB": (sens_principal.get("A", 0.0) + sens_principal.get("B", 0.0)) / sens_principal_tot,
        },
        "audited_sensitivity_principal_dissent_SCDB": {
            "n_excl_2_partial_maj": scdb_aud_n,
            "regime_counts": {k: scdb_aud_counts.get(k, 0) for k in ("A", "B", "C", "D")},
            "share_AB": (scdb_aud_counts.get("A", 0) + scdb_aud_counts.get("B", 0)) / scdb_aud_n,
            "share_notA": (scdb_aud_n - scdb_aud_counts.get("A", 0)) / scdb_aud_n,
        },
        "records": TOP20_OFFICIAL_AUDIT_RECORDS,
    }


def build_h6_audit_summary(
    h6_prec_raw: list[dict[str, Any]],
    h6_fn_raw: list[dict[str, Any]],
    h6_primary_point: float,
) -> dict[str, Any]:
    prec_ids = [r["caseId"] for r in h6_prec_raw]
    fn_ids = [r["caseId"] for r in h6_fn_raw]
    assert prec_ids == [r["caseId"] for r in H6_PRECISION_AUDIT_RECORDS], "H6 precision audit ID mismatch"
    assert fn_ids == [r["caseId"] for r in H6_FN_AUDIT_RECORDS], "H6 FN audit ID mismatch"

    n_p = len(H6_PRECISION_AUDIT_RECORDS)
    k_p = sum(1 for r in H6_PRECISION_AUDIT_RECORDS if r["true_partly_divided"])
    prec = k_p / n_p if n_p else None
    n_fn = len(H6_FN_AUDIT_RECORDS)
    k_fn = sum(1 for r in H6_FN_AUDIT_RECORDS if r["missed_partly_divided"])

    return {
        "precision_audit": {
            "n_audited": n_p,
            "true_positives": k_p,
            "precision": prec,
            "precision_str": f"{k_p}/{n_p} ({100.0 * k_p / n_p:.1f}%)" if n_p else "N/A (0 cited screen-positive leads)",
            "audited_precision_sensitivity_share": (h6_primary_point * prec) if prec is not None else 0.0,
            "records": H6_PRECISION_AUDIT_RECORDS,
        },
        "false_negative_audit": {
            "n_audited": n_fn,
            "false_negatives": k_fn,
            "false_negative_rate": k_fn / n_fn if n_fn else 0.0,
            "records": H6_FN_AUDIT_RECORDS,
        },
    }


def build_exploratory_boilerplate_diagnostic(
    cache_dir: Path,
    cap_ops: list[dict[str, Any]],
    cl_ops: list[dict[str, Any]] | None,
    v_primary: list[dict[str, Any]],
    unique_map: dict[tuple[str, int, int], str],
    nonunique_set: set[tuple[str, int, int]],
    comb: dict[str, Any],
) -> dict[str, Any]:
    """EXPLORATORY POST-AUDIT DIAGNOSTIC: Quantify Gregg (169 n.15) & Memoirs citation exposure."""
    v_by_id = {r["caseId"]: r for r in v_primary}
    v_ids = set(v_by_id)
    boilerplate_ids = {"1975-173", "1965-068"}  # Gregg v. Georgia (428 U.S. 153), Memoirs (383 U.S. 413)
    v_excl = v_ids - boilerplate_ids

    # Record-level matches for 428 U.S. 153, 169 n.15 inside CAP W_1500 Gregg hits
    gregg_hits = 0
    gregg_169n15 = 0
    pat_169 = re.compile(r"428\s*U\.?\s*S\.?\s*(?:153,\s*)?169\s*,?\s*n\.?\s*15")
    for op in cap_ops:
        if ("US", 428, 153) in op["keys_1500"] or ("SCT", 96, 2909) in op["keys_1500"]:
            gregg_hits += 1
            zp_name, mem = op["member_path"].split("/", 1)
            folder = "cap-f2d" if zp_name.startswith("f2d") else "cap"
            with zipfile.ZipFile(cache_dir / folder / zp_name) as zf:
                txt = zf.read(mem).decode("utf-8", errors="ignore")
            if pat_169.search(txt):
                gregg_169n15 += 1

    cap_excl_lnk = link_opinions_to_universe(cap_ops, "keys_1500", unique_map, v_excl, nonunique_set)
    cap_excl_h2 = evaluate_h2_h3_for_frame(cap_excl_lnk, v_by_id, run_bootstrap=True)
    cap_excl_h5 = evaluate_h5_exact(comb, v_primary, cap_excl_lnk)

    if cl_ops is not None:
        cl_excl_lnk = link_opinions_to_universe(cl_ops, "keys_1500", unique_map, v_excl, nonunique_set)
        cl_excl_h2 = evaluate_h2_h3_for_frame(cl_excl_lnk, v_by_id, run_bootstrap=True)
        cl_excl_h5 = evaluate_h5_exact(comb, v_primary, cl_excl_lnk)

    unw_bin = comb["U_all_5_9_far_v0"]["unweighted_mean_binary"]["float"]
    return {
        "status": "EXPLORATORY_POST_AUDIT_DIAGNOSTIC",
        "notice": "Strictly segregated from untouched pre-frozen Stage 1 verdicts (H2/H3/H5_cite remain NotJudged under primary CAP W_1500).",
        "excluded_boilerplate_caseIds": sorted(boilerplate_ids),
        "direct_gregg_169n15_proof": {
            "cap_w1500_gregg_hits": gregg_hits,
            "verbatim_169_n15_count": gregg_169n15,
            "verbatim_169_n15_share": gregg_169n15 / gregg_hits if gregg_hits else 0.0,
        },
        "CAP_W1500_excl_Gregg_Memoirs": {
            "n_matched_opinions": cap_excl_h2["n_matched_opinions"],
            "n_distinct_leads": cap_excl_h2["n_distinct_leads"],
            "regime_shares": cap_excl_h2["regime_shares"],
            "share_AB": cap_excl_h2["share_AB"],
            "cluster_boot_AB": cap_excl_h2["cluster_boot_AB"],
            "share_C": cap_excl_h2["share_C"],
            "cluster_boot_C": cap_excl_h2["cluster_boot_C"],
            "concentration": cap_excl_h2["concentration"],
            "H5_cite_binary_float": cap_excl_h5["cite_weighted"]["mean_binary"]["float"],
            "H5_cite_reduction_pct": (1.0 - cap_excl_h5["cite_weighted"]["mean_binary"]["float"] / unw_bin) * 100.0,
        },
        **({} if cl_ops is None else {"CourtListener_full_excl_Gregg_Memoirs": {
            "n_matched_opinions": cl_excl_h2["n_matched_opinions"],
            "n_distinct_leads": cl_excl_h2["n_distinct_leads"],
            "regime_shares": cl_excl_h2["regime_shares"],
            "share_AB": cl_excl_h2["share_AB"],
            "cluster_boot_AB": cl_excl_h2["cluster_boot_AB"],
            "share_C": cl_excl_h2["share_C"],
            "cluster_boot_C": cl_excl_h2["cluster_boot_C"],
            "concentration": cl_excl_h2["concentration"],
            "H5_cite_binary_float": cl_excl_h5["cite_weighted"]["mean_binary"]["float"],
            "H5_cite_reduction_pct": (1.0 - cl_excl_h5["cite_weighted"]["mean_binary"]["float"] / unw_bin) * 100.0,
        }}),
    }
