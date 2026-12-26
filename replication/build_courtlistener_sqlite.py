#!/usr/bin/env python3
"""Deterministic anonymous indexer for CourtListener 2026-09-30 bulk archives.

Reconstructs `courtlistener/opinions.sqlite` directly from the four public Free Law
Project S3 bulk CSV archives dated 2026-09-30:
  - courts-2026-09-30.csv.bz2
  - dockets-2026-09-30.csv.bz2
  - opinion-clusters-2026-09-30.csv.bz2
  - opinions-2026-09-30.csv.bz2
Base URL: https://com-courtlistener-storage.s3-us-west-2.amazonaws.com/bulk-data/

Uses only the Python standard library (automatically accelerating decompression via
`rapidgzip` if installed). Inserts all U.S. Supreme Court (`court='scotus'`) opinions
and all opinions matching the `Marks v. United States` screen deterministically sorted
by `(cluster, id, type, field)` into table `opinion` with index `c(cluster)`.

Usage:
  python3 -B build_courtlistener_sqlite.py --bulk-dir /path/to/cl-bz2 --out /path/to/courtlistener/opinions.sqlite
  python3 -B build_courtlistener_sqlite.py --verify-db /path/to/courtlistener/opinions.sqlite
"""

from __future__ import annotations

import argparse
import bz2
import csv
import hashlib
import html
import io
import json
import pathlib
import re
import sqlite3
import sys
from typing import Iterator

csv.field_size_limit(1 << 30)

CL_FEDERAL_APPELLATE_COURTS = (
    "ca1", "ca2", "ca3", "ca4", "ca5", "ca6", "ca7",
    "ca8", "ca9", "ca10", "ca11", "cadc", "cafc",
)

MARKS_BYTES_RE = re.compile(
    rb"430\s*U\.?\s*S\.?,?\s*(?:188|at\s*19[34])|Marks(?:</[a-z]+>)?\s+v\.?\s+U(?:nited|\.)",
    re.I,
)
ROW_START_RE = re.compile(rb'(?:^|\n)(?="\d+","\d{4}-\d\d-\d\d \d\d:\d\d:\d\d)')
CLUSTER_TAIL_RE = re.compile(rb'"(\d+)"\s*$')

OPINION_COLS = (
    "id", "date_created", "date_modified", "author_str", "per_curiam",
    "joined_by_str", "type", "sha1", "page_count", "download_url",
    "local_path", "plain_text", "html", "html_lawbox", "html_columbia",
    "html_anon_2020", "xml_harvard", "html_with_citations",
    "extracted_by_ocr", "author_id", "cluster_id",
)
TEXT_FIELDS = (
    "html_with_citations", "xml_harvard", "html_columbia",
    "html_lawbox", "html", "html_anon_2020", "plain_text",
)

CANONICAL_CONTENT_SQL = """
SELECT cluster, id, type, author, per_curiam, court, day, field, text
FROM opinion
WHERE court = 'scotus'
   OR (court IN ('ca1','ca2','ca3','ca4','ca5','ca6','ca7','ca8','ca9','ca10','ca11','cadc','cafc')
       AND why LIKE '%marks%')
ORDER BY cluster, id, type, field
"""


def open_bz2_binary(path: pathlib.Path):
    try:
        import rapidgzip  # type: ignore[import-not-found]
        return rapidgzip.IndexedBzip2File(str(path), parallelization=4)
    except ImportError:
        return bz2.open(path, "rb")


def iter_csv_rows(path: pathlib.Path) -> Iterator[list[str]]:
    with open_bz2_binary(path) as f:
        text_stream = io.TextIOWrapper(io.BufferedReader(f, 1 << 20), encoding="utf-8", errors="replace", newline="")
        yield from csv.reader(text_stream, escapechar="\\", doublequote=False)


def strip_html(raw: str) -> str:
    txt = re.sub(r"<(?:br|/p|/div|/h\d|/blockquote|/li|/footnote|/author)[^>]*>", "\n", raw, flags=re.I)
    txt = re.sub(r"<[^>]+>", "", txt)
    return re.sub(r"\n{3,}", "\n\n", html.unescape(txt)).strip()


def load_cluster_lookup(bulk_dir: pathlib.Path) -> dict[int, tuple[str, int]]:
    courts_rows = iter_csv_rows(bulk_dir / "courts-2026-09-30.csv.bz2")
    ch = next(courts_rows)
    cid_i, jur_i = ch.index("id"), ch.index("jurisdiction")
    fed_courts = {row[cid_i] for row in courts_rows if len(row) > max(cid_i, jur_i) and row[jur_i] in ("F", "FD")}

    docket_court: dict[int, str] = {}
    dockets_rows = iter_csv_rows(bulk_dir / "dockets-2026-09-30.csv.bz2")
    dh = next(dockets_rows)
    di, dc = dh.index("id"), dh.index("court_id")
    for row in dockets_rows:
        if len(row) > max(di, dc) and row[dc] in fed_courts:
            try:
                docket_court[int(row[di])] = row[dc]
            except ValueError:
                continue

    clusters: dict[int, tuple[str, int]] = {}
    cluster_rows = iter_csv_rows(bulk_dir / "opinion-clusters-2026-09-30.csv.bz2")
    clh = next(cluster_rows)
    ci, cd, df = clh.index("id"), clh.index("docket_id"), clh.index("date_filed")
    for row in cluster_rows:
        if len(row) <= max(ci, cd, df):
            continue
        try:
            cl_id, dk_id = int(row[ci]), int(row[cd])
        except ValueError:
            continue
        court = docket_court.get(dk_id, "other")
        day = int(row[df].replace("-", "")) if re.fullmatch(r"\d{4}-\d\d-\d\d", row[df]) else 0
        clusters[cl_id] = (court, day)
    return clusters


def compute_canonical_content_digest(db_path: pathlib.Path) -> dict[str, object]:
    conn = sqlite3.connect(f"file:{db_path}?mode=ro", uri=True)
    try:
        h = hashlib.sha256()
        n_scotus = 0
        n_app = 0
        for row in conn.execute(CANONICAL_CONTENT_SQL):
            if row[5] == "scotus":
                n_scotus += 1
            else:
                n_app += 1
            rec = "\x1f".join("" if v is None else str(v) for v in row) + "\x1e"
            h.update(rec.encode("utf-8"))
        return {
            "scotus_rows": n_scotus,
            "federal_appellate_marks_rows": n_app,
            "total_rows": n_scotus + n_app,
            "canonical_content_sha256": h.hexdigest(),
        }
    finally:
        conn.close()


def verify_sqlite_content(db_path: pathlib.Path, manifest_path: pathlib.Path) -> dict[str, object]:
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    rec = manifest["courtlistener_reconstruction"]
    got = compute_canonical_content_digest(db_path)
    assert got["scotus_rows"] == rec["scotus_rows"], f"SCOTUS row mismatch: {got['scotus_rows']} != {rec['scotus_rows']}"
    assert got["federal_appellate_marks_rows"] == rec["federal_appellate_marks_rows"], (
        f"Federal appellate Marks row mismatch: {got['federal_appellate_marks_rows']} != {rec['federal_appellate_marks_rows']}"
    )
    assert got["canonical_content_sha256"] == rec["canonical_content_sha256"], (
        f"Canonical content SHA-256 mismatch: {got['canonical_content_sha256']} != {rec['canonical_content_sha256']}"
    )
    return got


def build_sqlite(bulk_dir: pathlib.Path, out_path: pathlib.Path) -> None:
    for req in (
        "courts-2026-09-30.csv.bz2",
        "dockets-2026-09-30.csv.bz2",
        "opinion-clusters-2026-09-30.csv.bz2",
        "opinions-2026-09-30.csv.bz2",
    ):
        p = bulk_dir / req
        assert p.exists(), f"Missing CourtListener bulk archive: {p}"

    clusters = load_cluster_lookup(bulk_dir)
    kept: list[tuple[int, int | None, str, str, str, str, int, str, str, str]] = []
    rest = b""
    opinions_bz2 = bulk_dir / "opinions-2026-09-30.csv.bz2"

    def process_chunk(buf: bytes) -> None:
        starts = [m.end() for m in ROW_START_RE.finditer(buf)] + [len(buf)]
        for a, z in zip(starts, starts[1:]):
            raw = buf[a:z]
            m = CLUSTER_TAIL_RE.search(raw[-60:])
            if not m:
                continue
            cl_id = int(m.group(1))
            court, day = clusters.get(cl_id, ("other", 0))
            why: list[str] = []
            if court == "scotus":
                why.append("scotus")
            if MARKS_BYTES_RE.search(raw):
                why.append("marks")
            if not why:
                continue
            try:
                parsed = next(
                    csv.reader(
                        io.StringIO(raw.decode("utf-8", "replace"), newline=""),
                        escapechar="\\",
                        doublequote=False,
                    )
                )
                row_map = dict(zip(OPINION_COLS, parsed))
            except Exception as exc:
                kept.append((cl_id, None, "parse error", str(exc)[:80], "", court, day, ",".join(why), "", ""))
                continue
            fld = next((k for k in TEXT_FIELDS if len(row_map.get(k) or "") > 200), "plain_text")
            txt = row_map.get(fld) or ""
            if fld != "plain_text":
                txt = strip_html(txt)
            kept.append((
                cl_id,
                int(row_map["id"]),
                row_map["type"],
                row_map["author_str"],
                row_map["per_curiam"],
                court,
                day,
                ",".join(why),
                fld,
                txt,
            ))

    with open_bz2_binary(opinions_bz2) as f:
        while True:
            chunk = f.read(1 << 26)
            if not chunk:
                break
            buf = rest + chunk
            cut = -1
            for m in ROW_START_RE.finditer(buf, max(0, len(buf) - (1 << 25))):
                cut = m.end()
            if cut <= 0:
                for m in ROW_START_RE.finditer(buf):
                    cut = m.end()
            if cut <= 0:
                rest = buf
                continue
            rest = buf[cut:]
            process_chunk(buf[:cut])
    if rest:
        process_chunk(rest)

    # Sort deterministically for reproducible database content
    kept.sort(key=lambda r: (r[0], -1 if r[1] is None else r[1], r[2], r[8]))

    out_path.parent.mkdir(parents=True, exist_ok=True)
    if out_path.exists():
        out_path.unlink()
    conn = sqlite3.connect(out_path)
    try:
        conn.execute(
            "CREATE TABLE opinion("
            "cluster integer, id integer, type text, author text, per_curiam text, "
            "court text, day integer, why text, field text, text text)"
        )
        conn.executemany("INSERT INTO opinion VALUES (?,?,?,?,?,?,?,?,?,?)", kept)
        conn.execute("CREATE INDEX c ON opinion(cluster)")
        conn.commit()
    finally:
        conn.close()

    digest = compute_canonical_content_digest(out_path)
    print(f"Built {out_path} ({len(kept)} kept rows): {json.dumps(digest, sort_keys=True)}")


def main() -> int:
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--bulk-dir", type=pathlib.Path, help="Directory holding the 4 CourtListener 2026-09-30 .csv.bz2 archives")
    mode.add_argument("--verify-db", type=pathlib.Path, help="Verify canonical row-content SHA-256 of an existing opinions.sqlite")
    parser.add_argument("--out", type=pathlib.Path, help="Output path for opinions.sqlite (required with --bulk-dir)")
    args = parser.parse_args()

    if args.bulk_dir is not None:
        if args.out is None:
            parser.error("--out is required when using --bulk-dir")
        build_sqlite(args.bulk_dir, args.out)
        return 0

    manifest_path = pathlib.Path(__file__).resolve().parent / "external_manifest.json"
    info = verify_sqlite_content(args.verify_db, manifest_path)
    print(f"CourtListener canonical content VERIFIED: {json.dumps(info, sort_keys=True)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
