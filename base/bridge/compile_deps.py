"""Replay the subset of Qiao's December 2026 archive needed for small_end.
Inputs must be present under build/qiao, with relative paths and exact hashes.
This helper never edits the upstream files. Use the author's portable Region.lean.
"""
from pathlib import Path
import os,sys,subprocess,hashlib,re,shutil,time
root=Path(__file__).resolve().parents[1]
base=root/'build'/'qiao'
obj=root/'build'/'qobj'
source=root/'build'/'qbuild'
for p in (source,obj):p.mkdir(parents=True,exist_ok=True)
env=dict(os.environ)
env['LEAN_PATH']=str(obj)+':'+env['LEAN_PATH']
def digest(data):return hashlib.sha256(data).hexdigest()
seen=set()
def build(mod):
    if mod in seen or mod.split('.')[0] in {'Mathlib','Std','Lean','Init','Batteries'}:return
    assert re.fullmatch(r'[A-Za-z_][A-Za-z_.0-9]*',mod)
    rel=mod.replace('.','/')+'.lean'
    name='portable/Region.lean' if mod=='Frame5.Region' else 'lean/'+rel
    src=base/name
    content=src.read_bytes()
    assert digest(content)==hashes[name],name
    for dep in re.findall(r'^(?:public )?import ([A-Za-z_][A-Za-z_.0-9]*)',content.decode(),flags=re.M):
        build(dep)
    # Mathlib 4.31 no longer automatically unfolds addY here. Unfold
    # the definitions explicitly in these two proof steps, in the copy only.
    if mod=='Erdos307.TailAudit.ECModuleChecks':
        t=content.decode().splitlines(keepends=True)
        for j in (441,458):
            assert 'WeierstrassCurve.Affine.negY]' in t[j]
            t[j]=t[j].replace('WeierstrassCurve.Affine.negY]', 'WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY]')
        content=''.join(t).encode()
    dest=source/rel
    dest.parent.mkdir(parents=True,exist_ok=True)
    if not dest.is_file() or dest.read_bytes()!=content: dest.write_bytes(content)
    out=obj/(rel[:-5]+'.olean')
    out.parent.mkdir(parents=True,exist_ok=True)
    seen.add(mod)
    if out.is_file() and out.stat().st_mtime>dest.stat().st_mtime and '--clean' not in sys.argv:
        return
    log=out.with_suffix('.log')
    print('checking',len(seen),mod,flush=True)
    with log.open('w') as fp:
        proc=subprocess.run(['lean','--trust=0','-j2','-s','65536','-o',str(out),rel],
                       env=env,cwd=source,stdout=fp,stderr=subprocess.STDOUT)
    if proc.returncode or 'sorryAx' in log.read_text():
        print(log.read_text()[:1300])
        raise SystemExit('check failed on '+mod)
hashes={n:h for h,n in (l.split('  ',1) for l in (root/'bridge'/'upstream.sha256').read_text().splitlines())}
build('Frame5.Region')
print('completed',len(seen),'modules',flush=True)

