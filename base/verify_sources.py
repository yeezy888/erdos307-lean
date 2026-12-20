"""Validate the integrity of the Lean sources and the optional full manifest, offline."""
import csv,hashlib,re,sys
from pathlib import Path
root=Path(__file__).resolve().parent
def verify(name,expected,size=None):
    p=root/name
    if not p.resolve().is_relative_to(root) or not p.is_file():raise SystemExit('missing '+name)
    b=p.read_bytes()
    if hashlib.sha256(b).hexdigest()!=expected:raise SystemExit('changed '+name)
    if size is not None and len(b)!=int(size):raise SystemExit('size mismatch '+name)
    return b
with (root/'lean-inventory.tsv').open(encoding='utf-8') as f:
    rows=list(csv.DictReader(f,delimiter='\t'))
for r in rows:
    b=verify(r['relative_path'],r['sha256'],r['bytes'])
    if re.search(rb'(?m)(?:^|\s)(?:sorry|admit|sorryAx|unsafe|native_decide)\b|^\s*axiom\s',b):
        raise SystemExit('inspect '+r['relative_path'])
if len({r['relative_path'] for r in rows})!=len(rows):raise SystemExit('duplicate source name')
print(len(rows),'Lean sources match the inventory.')
mf=root/'SHA256SUMS.txt'
if mf.is_file():
    entries=mf.read_text(encoding='utf-8').splitlines()
    for line in entries:
        digest,name=line.split('  ',1)
        verify(name,digest)
    print(len(entries),'verification files match SHA256SUMS.txt.')
elif '--require-manifest' in sys.argv:
    raise SystemExit('Missing manifest')

