# Anonymous Replication Archive

**When Do Readings of the Marks Rule Disagree?**


The two PDF files and their LaTeX sources are in paper/venue. The paper/claims.csv ledger maps 22 claims to their evidence. The first 16 entries cover the original core, primary analysis and earlier checks. Entries C17–C22 cover the worked example and later exploratory analyses.

## What can be checked

The original seven Lean modules and the 89 selected results in Table S1 are unchanged. The companion lean/Davis.lean checks five outputs in Section 4.2 and a sixth under the rival interpretation of the third row. This is an illustration with stipulated inputs.

The primary analysis retains the original decision thresholds, 241 case records and 188 matched appellate opinions. The 52 header assessments use fixed AI-coded labels. Replay checks the original source extracts, selects the same IDs and recomputes the summaries. It cannot establish the legal correctness of those labels. The notes for Gregg, Bakke, Lockett, Gardner and Usery were clarified. The JSON key partial_majority_count describes the two partial-majority flags. No audit verdict changed.

The extensions directory contains the Table S10 and S11 analyses and the 76 record identifiers, target sets and pattern indicators for the two exploratory text checks. The 55 single-target deletions are recomputed from anonymized target sets and by independent weight redistribution. The six overlap witnesses are extracted from the 22 selected records using a retrospective text pattern. These checks supply no human classifications. The 55 primary weights in diagnostics.json are exact fractions. The self-contained offline test reconstructs the reference means and alternative weightings from the archived inputs. It checks the 16 plotted confidence intervals against the numerical percentiles. To rebuild the inputs from source, use the SCDB and CAP command below.

    python3 -B replay.py --external-dir DIR --cap-only

Use Python 3.11 or newer with assertions enabled. DIR is the parent of cap, cap-f2d and scdb-2026r1. This route covers all primary frames and both CAP exclusion checks without loading CourtListener. The optional full mode also rebuilds the CourtListener comparisons. The separate Tier 3 study is archived only.

To compile both PDFs, work in a copy. Use Tectonic in the venue directory as described below, or run these commands with TeX Live. Compiling creates additional files and the archive verifier checks the exact file inventory.

    cd paper/venue
    latexmk -pdf -interaction=nonstopmode -halt-on-error manuscript.tex supplement.tex



---

## 1. Archive Contents

The archive includes all formal proofs, Python analysis and verification scripts, derived data, figure code and paper sources. External raw files are listed in the manifests.

- `lean/` — All seven dependency-free core Lean 4.35.0 modules (`MarksCore.lean`, `SpatialSeparation.lean`, `PartialCertifier.lean`, `CombinatoricsExact.lean`, `EssentialReads.lean`, `TableBoundary.lean`, `MarksPrototype.lean`; 89 audited public theorems, 185 total theorem declarations, zero warnings, standard axioms only).
- `src/` — Deterministic Python standard-library-only implementation (`scdb_census.py`, `combinatorics.py`, `appellate_citations.py`, `audits_and_diagnostics.py`, `certifier_eval.py` including `essential_indices` and `least_resolving_set_check`, `sensitivity_v2.py`).
- `tests/test_all.py` — Full unit-test suite (15 test cases including 30 live Lean 4 ↔ Python `PartialCertifier` & `EssentialReads` fuzz cases on 3-or-4-bloc lineups across 12 tested outputs, 54,998 Python-only Theorem 9 consistency checks [exhaustive over ≤4 blocs; selected readings for 5–9 blocs] & `{00, 11}` boundary checks, exhaustive `n=1,2,3` Theorem 10 cube enumeration [273 tables, 147 isometric, 6,648 labelings, 52,816 candidate sets, 632 multiple-minimal, 0 discrepancies] + `{a=b, a XOR c}` & unique-min-size witnesses, 80+ brute-force inclusion-exclusion cross-checks, Theorem 2(b) 41,287-combination finite regression, 890-row union-mask recount, same-regime *Gregg*/*Gardner* bloc-size sensitivity, census drivers, and 4-row Tier 3 counterfactual replay).
- `results/` — Complete deterministic empirical, combinatorial, formal-audit, v2 sensitivity, and three-tier certifier outputs (`16` JSON files including `sensitivity_v2.json`, plus `v_primary_census.csv`).
- `paper/` — Programmatic asset generator (`build_paper_assets.py`), raw-byte-verified `claims.csv`, `references.bib`, generated macros/figures/supplement tables, and `paper/venue/` (`manuscript.tex`, `manuscript.pdf`, `supplement.tex`, `supplement.pdf`).
- `external_manifest.json` & `corpus_manifest.tsv` — Exact SHA-256 digests, byte sizes, and deterministic CourtListener reconstruction specs for all external public corpora (SCDB 2026 Release 01, 1,639 Caselaw Access Project zip archives, and CourtListener 2026-09-30 bulk snapshot).
- `build_courtlistener_sqlite.py` — Standalone anonymous Python script reconstructing `courtlistener/opinions.sqlite` deterministically from the four public Free Law Project 2026-09-30 bulk `.csv.bz2` files and verifying its canonical row-content SHA-256.
- `check_archive.py` & `replay.py` — Standalone offline and external verification runners.
- `SHA256SUMS` — Complete SHA-256 inventory of every file in this archive.

---

## 2. Quick Offline Verification (No External Data Downloads Required)

Requires Python 3.11+ (standard library only) and Lean 4.35.0 (`lean` on `PATH`, via `LEAN_BIN`, or installed via `elan`). From the extracted archive root:

```sh
python3 -B check_archive.py
```

This executes five independent checks (failing closed if Lean 4 is missing or if any unit test is skipped; pass `--allow-skip-lean` only if inspecting on a machine without Lean):
1. **SHA-256 inventory check:** verifies every file against `SHA256SUMS` (zero missing, modified, or unexpected files).
2. **Generic double-anonymous leak scan:** scans every text file (with zero exclusions) for personal filesystem roots and email addresses.
3. **Cold Lean 4.35.0 compilation & axiom audit:** checks exact pinned version token `4.35.0` unconditionally, compiles the seven core modules and the Davis example into an isolated temporary directory with zero errors/warnings, and verifies only standard axioms (`propext`, `Quot.sound`, `Classical.choice`) across all 89 audited core results. Both Davis results use only propext.
4. **Unit & Lean-to-Python fuzz suite:** runs `tests/test_all.py` via direct `unittest.TestResult` inspection (15/15 tests, asserting zero skipped tests when Lean is active; also runs `sensitivity_v2.py` deterministic verification).
5. **Paper assets and analyses**. The check rebuilds seven generated assets, inspects the abstract length and verifies supporting manifests. It also runs extensions/offline.py. This does not check current journal rules or recompile the PDFs.

Alternatively, run offline replay or local full-evaluator timing benchmarks directly:

```sh
python3 -B replay.py --no-external
python3 -B src/sensitivity_v2.py --verify --benchmark
```

---

## 3. Full External Rebuild from Public Archives

Third-party public datasets are not redistributed in this archive. To verify and recompute empirical results from raw public sources, place the pinned archives under a single directory `<EXTERNAL_DIR>` matching `external_manifest.json` and `corpus_manifest.tsv`:

1. **Supreme Court Database (2026 Release 01, ~2.4 MB):**
   Download `SCDB_2026_01_caseCentered_Citation.csv.zip` and `SCDB_2026_01_justiceCentered_Citation.csv.zip` from `https://scdb.la.psu.edu/data/2026-release-01/` into `<EXTERNAL_DIR>/scdb-2026r1/`.
2. **Caselaw Access Project (CAP, ~7.25 GB across 1,639 zips):**
   Download `us-329.zip`..`us-572.zip` (`<EXTERNAL_DIR>/cap/`), `f2d-540.zip`..`f2d-999.zip` (`<EXTERNAL_DIR>/cap-f2d/`), and `f3d-1.zip`..`f3d-935.zip` (`<EXTERNAL_DIR>/cap/`) from `https://static.case.law` matching `corpus_manifest.tsv`. For example, the local file cap/f3d-825.zip comes from https://static.case.law/f3d/825.zip. The other series use the same naming convention.
3. **CourtListener Bulk Snapshot (30 September 2026, ~62.9 GB compressed bulk CSVs → ~1.4 GB SQLite index):**
   Download the four public bulk files from `https://com-courtlistener-storage.s3-us-west-2.amazonaws.com/bulk-data/` into `<CL_BULK_DIR>`:
   - `courts-2026-09-30.csv.bz2` (81,226 bytes)
   - `dockets-2026-09-30.csv.bz2` (5,144,011,100 bytes)
   - `opinion-clusters-2026-09-30.csv.bz2` (2,467,613,433 bytes)
   - `opinions-2026-09-30.csv.bz2` (55,252,643,429 bytes)

   Build and cryptographically verify `<EXTERNAL_DIR>/courtlistener/opinions.sqlite` using the included deterministic indexer (Python stdlib `bz2`; optionally `pip install rapidgzip` for faster parallel decompression):
   ```sh
   python3 -B build_courtlistener_sqlite.py --bulk-dir <CL_BULK_DIR> --out <EXTERNAL_DIR>/courtlistener/opinions.sqlite
   python3 -B build_courtlistener_sqlite.py --verify-db <EXTERNAL_DIR>/courtlistener/opinions.sqlite
   ```
   `replay.py` accepts either an exact SQLite file SHA-256 match or an exact canonical row-content SHA-256 match across all 177,750 U.S. Supreme Court rows and 1,161 federal-appellate `Marks` rows ordered by `(cluster, id, type, field)`, making independent reconstruction invariant to SQLite page layout.

4. **Run an external recomputation (`--no-external` and `--external-dir` are mutually exclusive):**
   - **Fast SCDB-only mode** (verifies SCDB digests, exact combinatorics, SCDB 3-variant census with counts/Wilson CIs/H1/H4 verdicts, exact rational `H5_scdb` binary & 3-valued rates/reduction/verdict, and `PartialCertifier` Tiers 1–2 against `results/*.json`):
     ```sh
     python3 -B replay.py --external-dir <EXTERNAL_DIR> --scdb-only
     ```
   - **Full external mode** (additionally verifies all 1,639 CAP zips and CourtListener SQLite, recomputing CAP F.2d+F.3d+U.S., CourtListener full & post-CAP, all `H2`/`H3`/`H5`/`H6` primary and sensitivity frames, Stopping Rule #3 top-22 & H6 official-header audits, and the exploratory *Gregg*/*Memoirs* diagnostic against `results/*.json`):
     ```sh
     python3 -B replay.py --external-dir <EXTERNAL_DIR>
     ```

**Archived-only component:** The segregated exploratory Tier 3 retrospective diagnostic (`results/certifier_eval.json`, key `tier3_segregated_batch02_diagnostic`) analyzes a separate previously archived 60-case exploratory corpus kept strictly outside primary confirmatory hypotheses `H1`–`H6` and is not recomputed from external public archives; its deterministic certifier logic is verified by `src/certifier_eval.py` and `tests/test_all.py`.

---

## 4. Alternative PDF build

The included PDFs used Tectonic 0.17.0. Matching the TeX resource bundle matters for byte comparison. The documents use LaTeX and BibTeX (`pgfplots`, `tikz`, `natbib`, `booktabs`, `microtype`, `hyperref`, `lmodern`):

```sh
cd paper/venue
export SOURCE_DATE_EPOCH=1798243200
tectonic -Z deterministic-mode manuscript.tex
tectonic -Z deterministic-mode supplement.tex
```
