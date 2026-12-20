"""Offline file-integrity and source-inventory checks for release v1.0.0."""
from pathlib import Path, PurePosixPath
import csv
import hashlib
import re
import sys

if not __debug__ or sys.version_info < (3, 10):
    raise SystemExit("Use Python 3.10 or later with assertions enabled.")
ROOT = Path(__file__).resolve().parent

def digest(p):
    sha = hashlib.sha256()
    with p.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            sha.update(block)
    return sha.hexdigest()

def check_manifest(name):
    mf = ROOT / name
    rows = {}
    for line in mf.read_text(encoding="utf-8").splitlines():
        expected, rel = line.split("  ", 1)
        assert re.fullmatch(r"[a-f0-9]{64}", expected), name
        assert rel not in rows and "\\" not in rel, rel
        parts = PurePosixPath(rel)
        assert not parts.is_absolute() and ".." not in parts.parts, rel
        p = mf.parent / rel
        assert p != mf and p.resolve().is_relative_to(mf.parent), rel
        assert not p.is_symlink() and p.is_file(), f"missing or linked {rel}"
        assert digest(p) == expected, f"changed {rel}"
        rows[rel] = expected
    print(f"{name} verified ({len(rows)} entries).")
    return rows

files = check_manifest("SHA256SUMS")
for sub in ("base/SHA256SUMS.txt", "latest/SHA256SUMS"):
    for rel, sha in check_manifest(sub).items():
        assert files[str(PurePosixPath(sub).parent / rel)] == sha
with (ROOT / "base/lean-inventory.tsv").open(encoding="utf-8") as f:
    inventory = list(csv.DictReader(f, delimiter="\t"))
assert len(inventory) == 191
entries = {"base/" + row["relative_path"] for row in inventory}
assert len(entries) == 191
for row in inventory:
    f = "base/" + row["relative_path"]
    assert files[f] == row["sha256"]
    assert (ROOT / f).stat().st_size == int(row["bytes"])
latest = {p for p in files if p.startswith("latest/lean/") and p.endswith(".lean")}
assert len(latest) == 25
assert entries | latest == {p for p in files if p.endswith(".lean")}
for p in sorted(entries | latest):
    src = (ROOT / p).read_text(encoding="utf-8")
    suspect = re.search(r"(?m)(?:^|\s)(?:sorry|admit|sorryAx|unsafe|native_decide)\b|^\s*axiom\s", src)
    assert not suspect, p
print("The two inventories account for 191 + 25 Lean files.")
print("Integrity and source checks passed. Run the proof and arithmetic checks separately.")
