#!/usr/bin/env python3
"""Standalone clean-extraction verifier for the anonymous replication archive.

Checks:
  1. SHA256SUMS integrity (exact match, zero missing/unexpected files).
  2. Generic double-anonymous leak scan across ALL text files (including this script).
  3. Cold Lean 4.35.0 compilation & axiom audit (7 core modules, 89 audited results, two companion results,
     exact pinned version-token check enforced unconditionally without assert).
  4. Python unit-test & Lean<->Python fuzz suite (`tests/test_all.py`, inspecting
     TestResult objects directly; 15/15 tests with 0 skipped when Lean is active).
  5. Raw-byte paper asset & `claims.csv` verification, external manifest checks, and
     150-250 word editorial abstract target (using exact TeX control-sequence expansion).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
EXPECTED_LEAN_VERSION = "4.35.0"
EXPECTED_THEOREM_COUNT = 89
EXPECTED_TEST_COUNT = 15
LEAN_MODULES = [
    "MarksPrototype.lean",
    "MarksCore.lean",
    "SpatialSeparation.lean",
    "PartialCertifier.lean",
    "CombinatoricsExact.lean",
    "EssentialReads.lean",
    "TableBoundary.lean",
    "Davis.lean",
]

# Purely generic anonymity patterns (personal filesystem roots and email addresses)
GENERIC_LEAK_PATTERNS = [
    re.compile(r"/" r"Users/[A-Za-z0-9._-]+"),
    re.compile(r"/" r"home/[A-Za-z0-9._-]+"),
    re.compile(r"C:\\Users\\", re.I),
    re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}"),
]

TEXT_EXTS = {
    ".py", ".lean", ".tex", ".bib", ".csv", ".tsv", ".json", ".md", ".txt",
}


def _require(cond: bool, msg: str) -> None:
    """Unconditional check that cannot be bypassed by `python3 -O`."""
    if not cond:
        raise RuntimeError(msg)


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def find_lean() -> str | None:
    env_bin = os.environ.get("LEAN_BIN")
    if env_bin and pathlib.Path(env_bin).exists():
        return env_bin
    elan = pathlib.Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.35.0" / "bin" / "lean"
    if elan.exists():
        return str(elan)
    found = shutil.which("lean")
    if found:
        return found
    return None


def parse_lean_version_token(ver_line: str) -> str:
    """Extract the exact Lean version token from `lean --version` output."""
    m = re.search(r"\bversion\s+([0-9A-Za-z.+-]+)", ver_line)
    return m.group(1) if m else ""


def check_sha256sums() -> None:
    sums_path = ROOT / "SHA256SUMS"
    _require(sums_path.exists(), "Missing SHA256SUMS")
    expected: dict[str, str] = {}
    for line in sums_path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        digest, rel = line.split("  ", 1)
        expected[rel] = digest

    actual_files = sorted(
        p.relative_to(ROOT).as_posix()
        for p in ROOT.rglob("*")
        if p.is_file() and p != sums_path and "__pycache__" not in p.parts
    )
    _require(
        set(actual_files) == set(expected.keys()),
        f"File inventory mismatch: missing={sorted(set(expected) - set(actual_files))}, "
        f"extra={sorted(set(actual_files) - set(expected))}",
    )
    bad = [rel for rel, exp_h in expected.items() if sha256_file(ROOT / rel) != exp_h]
    _require(not bad, f"SHA-256 mismatch on: {bad}")
    print(f"[1/5] SHA256SUMS PASS ({len(expected)} files verified).")


def check_leaks() -> None:
    hits = []
    for p in sorted(ROOT.rglob("*")):
        if not p.is_file() or "__pycache__" in p.parts:
            continue
        if p.suffix.lower() not in TEXT_EXTS:
            continue
        text = p.read_text(encoding="utf-8", errors="replace")
        for pat in GENERIC_LEAK_PATTERNS:
            m = pat.search(text)
            if m:
                hits.append((p.relative_to(ROOT).as_posix(), pat.pattern, m.group(0)))
    _require(not hits, f"Generic anonymity/path leaks detected: {hits}")
    print("[2/5] Generic double-anonymous leak scan PASS (0 leaks across all text files).")


def check_lean(allow_skip_lean: bool) -> str | None:
    lean_bin = find_lean()
    if not lean_bin:
        if allow_skip_lean:
            print("[3/5] SKIPPED: Lean 4 binary not found (permitted via --allow-skip-lean).")
            return None
        raise RuntimeError(
            "Lean 4.35.0 binary not found on PATH or ~/.elan; install Lean 4.35.0 or pass --allow-skip-lean."
        )
    ver = subprocess.run([lean_bin, "--version"], capture_output=True, text=True, check=False)
    _require(ver.returncode == 0, f"Failed running {lean_bin} --version: {ver.stderr}")
    ver_line = (ver.stdout or "").strip().splitlines()[0] if ver.stdout else ""
    parsed_ver = parse_lean_version_token(ver_line)
    if parsed_ver != EXPECTED_LEAN_VERSION:
        raise RuntimeError(
            f"Expected exact pinned Lean version {EXPECTED_LEAN_VERSION!r}, "
            f"found {parsed_ver!r} in: {ver_line!r}"
        )

    lean_dir = ROOT / "lean"
    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = pathlib.Path(tmp)
        env = dict(os.environ)
        env["LEAN_PATH"] = str(tmp_path)
        total_thms = 0
        for mod in LEAN_MODULES:
            src = lean_dir / mod
            _require(src.exists(), f"Missing {src}")
            raw = src.read_text(encoding="utf-8")
            code_only = re.sub(r"/-.*?-/", "", raw, flags=re.S)
            code_only = re.sub(r"--[^\n]*", "", code_only)
            _require(not re.search(r"\b(?:sorry|admit|native_decide)\b", code_only), f"Forbidden token in {mod}")
            cmd = [lean_bin, "-R", str(lean_dir)]
            if mod != "MarksPrototype.lean":
                cmd += ["-o", str(tmp_path / f"{src.stem}.olean")]
            cmd.append(str(src))
            res = subprocess.run(
                cmd,
                cwd=str(lean_dir),
                capture_output=True,
                text=True,
                env=env,
                check=False,
            )
            _require(res.returncode == 0, f"Lean compile failed on {mod}:\n{res.stdout}\n{res.stderr}")
            _require(not res.stderr.strip(), f"Lean stderr/warnings on {mod}:\n{res.stderr}")
            _require("warning:" not in res.stdout.lower(), f"Lean warning on {mod}:\n{res.stdout}")
            joined = re.sub(r"\n\s+", " ", res.stdout)
            if mod == "Davis.lean":
                expected = {f"'MarksIdentifiability.Davis.{name}' depends on axioms: [propext]"
                            for name in ("crossing", "consideration")}
                _require(set(joined.strip().splitlines()) == expected, f"Companion axiom audit failed: {joined}")
                print("[3/5] Davis.crossing and Davis.consideration verified, propext only.")
                continue
            for line in joined.splitlines():
                m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line.strip())
                if m:
                    total_thms += 1
                    axs = {x.strip() for x in m.group(2).split(",") if x.strip()}
                    _require(axs.issubset(ALLOWED_AXIOMS), f"Disallowed axiom in {m.group(1)}: {axs}")
        _require(
            total_thms == EXPECTED_THEOREM_COUNT,
            f"Expected {EXPECTED_THEOREM_COUNT} audited public theorems, got {total_thms}",
        )
    print(f"[3/5] Lean 4 cold compile & axiom audit PASS ({len(LEAN_MODULES)-1} core modules + 1 illustration, {total_thms} audited theorems, 0 warnings; {ver_line}).")
    return lean_bin


def check_tests(lean_bin: str | None, allow_skip_lean: bool) -> None:
    env = dict(os.environ)
    if lean_bin:
        env["LEAN_BIN"] = lean_bin
    # Inspect TestResult directly rather than parsing wrapped verbose stderr lines
    # (Python 3.12+ prints multi-line test ID + docstring descriptions).
    runner = """
import json, unittest
suite = unittest.defaultTestLoader.discover('tests')
out = unittest.TextTestRunner(verbosity=2).run(suite)
print(json.dumps(dict(
    n=out.testsRun,
    skipped=[[test.id(), why] for test, why in out.skipped],
)))
raise SystemExit(0 if out.wasSuccessful() else 1)
"""
    res = subprocess.run(
        [sys.executable, "-B", "-c", runner],
        cwd=str(ROOT),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode != 0:
        raise RuntimeError(f"Unit tests failed:\n{res.stdout}\n{res.stderr}")
    stdout_lines = [ln for ln in res.stdout.strip().splitlines() if ln.strip()]
    _require(bool(stdout_lines), f"Missing JSON summary from unittest runner:\n{res.stderr}")
    result = json.loads(stdout_lines[-1])

    expected_skips: list[list[str]] = []
    if lean_bin is None:
        if not allow_skip_lean:
            raise RuntimeError("Lean unavailable without explicit --allow-skip-lean opt-in")
        expected_skips = [[
            "test_all.TestCertifierAndLeanEquivalence.test_lean_python_fuzz_equivalence",
            "Lean 4.35.0 not installed",
        ]]
    if result != {"n": EXPECTED_TEST_COUNT, "skipped": expected_skips}:
        raise RuntimeError(f"Unexpected test count or skip data: {result}\n{res.stderr}")

    if lean_bin is not None:
        status_note = f"{EXPECTED_TEST_COUNT}/{EXPECTED_TEST_COUNT} run, 0 skipped"
    else:
        status_note = f"{EXPECTED_TEST_COUNT - 1}/{EXPECTED_TEST_COUNT} run, 1 Lean-only fuzz test skipped (--allow-skip-lean)"
    print(f"[4/5] Python unit & Lean<->Python fuzz tests PASS ({status_note}).")


def expand_tex_macros(text: str, macro_map: dict[str, str]) -> str:
    """Exact TeX control-sequence replacement without substring-prefix collisions."""
    pat = re.compile(r"\\([A-Za-z]+)(?:\{\})?(?![A-Za-z])")
    return pat.sub(lambda m: macro_map[m.group(1)] if m.group(1) in macro_map else m.group(0), text)


def check_paper_and_venue() -> None:
    res = subprocess.run(
        [sys.executable, "-B", str(ROOT / "paper" / "build_paper_assets.py"), "--verify"],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    _require(res.returncode == 0, f"build_paper_assets.py --verify failed:\n{res.stdout}\n{res.stderr}")

    # Check the editorial working range for the abstract
    venue_tex = (ROOT / "paper" / "venue" / "manuscript.tex").read_text(encoding="utf-8")
    m = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", venue_tex, re.S)
    _require(m is not None, "Abstract block not found in paper/venue/manuscript.tex")
    assert m is not None
    macros_tex = (ROOT / "paper" / "generated_macros.tex").read_text(encoding="utf-8")
    macro_map = dict(re.findall(r"\\newcommand\{\\([A-Za-z]+)\}\{([^}]*)\}", macros_tex))
    abs_txt = expand_tex_macros(m.group(1), macro_map)
    abs_txt = re.sub(r"\\(?:emph|textbf|texttt)\{([^}]*)\}", r"\1", abs_txt)
    abs_txt = re.sub(r"\\[A-Za-z]+\s*", " ", abs_txt)
    abs_txt = abs_txt.replace("{", " ").replace("}", " ").replace("~", " ").replace("---", " ").replace("$", " ")
    words = [w for w in re.split(r"\s+", abs_txt.strip()) if w]
    _require(150 <= len(words) <= 250, f"Venue abstract word count {len(words)} outside [150, 250]")

    # Verify external_manifest.json, corpus_manifest.tsv, and CourtListener indexer script
    ext_manifest = json.loads((ROOT / "external_manifest.json").read_text(encoding="utf-8"))
    _require(len(ext_manifest.get("single_archives", {})) == 3, "Expected 3 single external archives in external_manifest.json")
    cl_rec = ext_manifest.get("courtlistener_reconstruction", {})
    _require(len(cl_rec.get("source_bulk_files", {})) == 4, "Expected 4 CourtListener bulk source entries")
    _require(len(cl_rec.get("canonical_content_sha256", "")) == 64, "Missing CourtListener canonical_content_sha256")
    cl_builder = ROOT / "build_courtlistener_sqlite.py"
    _require(cl_builder.exists(), "Missing build_courtlistener_sqlite.py")
    compile(cl_builder.read_bytes(), cl_builder.name, "exec")

    cap_meta = ext_manifest.get("cap_corpus_manifest", {})
    cap_tsv = ROOT / "corpus_manifest.tsv"
    _require(sha256_file(cap_tsv) == cap_meta.get("sha256"), "corpus_manifest.tsv SHA-256 mismatch vs external_manifest.json")
    cap_rows = cap_tsv.read_text(encoding="utf-8").splitlines()[1:]
    _require(len(cap_rows) == cap_meta.get("zip_count") == 1639, f"Expected 1639 CAP rows, got {len(cap_rows)}")

    _require((ROOT / "paper" / "venue" / "manuscript.pdf").exists(), "Missing venue manuscript.pdf")
    _require((ROOT / "paper" / "venue" / "supplement.pdf").exists(), "Missing venue supplement.pdf")
    print(f"[5/5] Raw-byte paper assets, claims.csv, manifests, and abstract length checks PASS (abstract={len(words)} words in [150,250]).")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--allow-skip-lean",
        action="store_true",
        help="Allow skipping live Lean 4 compilation and Lean<->Python fuzz test if Lean is unavailable",
    )
    args = parser.parse_args()
    if not __debug__:
        parser.error("Python assertions must be enabled")

    if sys.version_info < (3, 11):
        parser.error("Use Python 3.11 or later.")
    check_sha256sums()
    check_leaks()
    lean_bin = check_lean(allow_skip_lean=args.allow_skip_lean)
    check_tests(lean_bin=lean_bin, allow_skip_lean=args.allow_skip_lean)
    check_paper_and_venue()
    subprocess.run([sys.executable, "-B", str(ROOT / "extensions" / "offline.py")], check=True, cwd=ROOT)
    if lean_bin is None:
        print("PARTIAL VERIFICATION PASSED (Lean compilation & fuzz equivalence skipped via --allow-skip-lean).")
    else:
        print("ALL ARCHIVE VERIFICATION CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
