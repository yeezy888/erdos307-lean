"""Optional. Retrieve only the upstream files used by bridge/Above1500.lean.
Files from the pinned public release are verified *before* they are saved.
Use --offline to check an existing source tree without any network access.
"""
import hashlib
from pathlib import Path
import sys
from urllib.request import urlopen
from time import sleep

root=Path(__file__).resolve().parents[1]
base=root/'build'/'qiao'
commit='658eb1e6cb684bc5d8566e3a02014aaf78da282d'
url='https://raw.githubusercontent.com/YichengQiao/erdos307-lean/'+commit+'/research/2026-12/'
digests={n:h for h,n in (s.split('  ',1) for s in (root/'bridge'/'upstream.sha256').read_text().splitlines())}
mods=[s.split()[2] for s in (root/'evidence'/'qiao-72.log').read_text().splitlines() if s.startswith('checking ')]
if len(set(mods))!=72:raise RuntimeError('bad dependency inventory')
def filename(m):
    if m=='Frame5.Region':return 'portable/Region.lean'
    return 'lean/'+m.replace('.','/')+'.lean'
def download(name):
    for i in range(3):
        try:
            with urlopen(url+name,timeout=60) as f:return f.read()
        except OSError:
            if i==2:raise
            sleep(2**i)
def check(name):
    if name not in digests or '..' in name or not name.startswith(('lean/','portable/')):
        raise RuntimeError(name)
    f=base/name
    if f.is_file() or '--offline' in sys.argv:b=f.read_bytes()
    else:b=download(name)
    if hashlib.sha256(b).hexdigest()!=digests[name]:raise RuntimeError('hash mismatch: '+name)
    if not f.exists():
        f.parent.mkdir(parents=True,exist_ok=True)
        f.write_bytes(b)
        print('fetched',name,flush=True)
for name in ['lean/UPSTREAM-LICENSE']+list(map(filename,mods)):check(name)
print('Verified the original 72 modules and upstream license for',commit)
