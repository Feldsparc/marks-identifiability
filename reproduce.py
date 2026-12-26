"""Check this distribution, then replay the Marks analysis in a clean copy."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check file integrity only")
    args = parser.parse_args()
    if not __debug__ or sys.version_info < (3, 11):
        parser.error("Use Python 3.11 or later with assertions enabled.")
    manifest = json.loads((ROOT / "manifest.json").read_bytes())
    source = ROOT / "replication"
    if source.is_symlink() or not source.is_dir():
        raise ValueError("Missing or unsafe replication directory")
    expected = set(manifest["files"])
    found = set()
    for entry in source.rglob("*"):
        if entry.is_symlink():
            raise ValueError(f"Unexpected link {entry}")
        if not entry.is_dir():
            found.add(entry.relative_to(ROOT).as_posix())
    if found != {name for name in expected if name.startswith("replication/")}:
        raise ValueError("Unexpected or missing replication file")
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        for name, pin in manifest["files"].items():
            path = ROOT / name
            if (not path.is_relative_to(ROOT) or path.resolve() != path or not path.is_file()
                    or path.relative_to(ROOT).as_posix() != name):
                raise ValueError("Missing or unsafe file " + name)
            data = path.read_bytes()
            if len(data) != pin["bytes"] or sha256(data).hexdigest() != pin["sha256"]:
                raise ValueError("Digest mismatch for " + name)
            if not args.check and (name in found or name == "checks.py"):
                copy = work / name
                copy.parent.mkdir(parents=True, exist_ok=True)
                with copy.open("xb") as stream:
                    stream.write(data)
        print(f"Distribution checksums match for {len(expected)} files.", flush=True)
        if args.check:
            return
        for script in ("check_archive.py", "../checks.py"):
            subprocess.run([sys.executable, "-IBSu", script], cwd=work / "replication", check=True)
    print("PASS. Offline replication and manuscript checks agree.")


if __name__ == "__main__":
    main()
