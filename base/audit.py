"""Quick consistency checks for the research bundle, using the Python stdlib.
The mathematical authority for the formal results is Lean. Nothing here
claims to repeat the expensive C++ searches or the Lean kernel replay.
"""
from pathlib import Path
from math import prod, gcd, isqrt
from fractions import Fraction as F
from hashlib import sha256
import gzip, json, re, sys, subprocess, os

root=Path(__file__).resolve().parent
os.chdir(root)
if not __debug__:raise RuntimeError('assertions required')
sys.dont_write_bytecode=True
if Path('SHA256SUMS').exists():
    pairs=[line.split('  ',1) for line in Path('SHA256SUMS').read_text().splitlines()]
    for digest,name in pairs:
        assert sha256(Path(name).read_bytes()).hexdigest()==digest,name
    print('SHA-256:',len(pairs),'files match')
for item in ['generate.py','fixed/genpratt.py','fixed/gencore.py','candidate41/generate41.py','bundle.py','cf61/make.py','cf61/verify_data.py','plus213/arithmetic.py']:
    subprocess.run([sys.executable,'-B',item,'--check'],check=True,stdout=subprocess.DEVNULL)
    print('source and tables OK:',item,flush=True)

def primes(n):
    return [p for p in range(2,n+1) if all(p%i for i in range(2,isqrt(p)+1))]
P=primes(2000)
def S(first,k):
    items=[p for p in P if p>=first][:k]
    assert len(items)==k
    return sum(F(1,p) for p in items)
assert S(2,50)<2 and S(2,213)<F(224,100)
assert S(2,57)<2 and S(2,66)<F(20259,10000)
assert S(2,58)<F(1998741,10**6) and S(2,59)<F(2002351,10**6)
assert S(2,58)+F(1,800)<2-F(2,10**18)
for n,x,y in [(186,20,1289),(204,2,4000),(204,3,5000),(174,34,1289)]:
    assert S(7,n)+F(x,y)<F(119999,10**5)
for n,x,y in [(63,1,40000),(55,9,331)]:assert S(5,n)+F(x,y)<F(118923,10**5)
assert F(31,36)-F(12,10**6)-(F(118923,10**5)+F(2,3))**2/4>0
assert F(6,5)*(253*10**111*32*10**58)**2<10**346
assert F(6,5)*(F(253*10**129,210))**2<10**259
assert F(6,5)*(F(154*10**225,210))**2<10**450
print('Rational bounds OK')

from candidate41 import generate41 as ix
assert gcd(5*ix.Y+6,6*ix.Y)==1
assert len(ix.d['groups'][0])==103 and len(ix.d['groups'][1])==105
assert ix.R*53<ix.n*ix.L and ix.R<ix.L**54
assert ix.R2*61<ix.n2*ix.B and ix.R2<ix.B**62
assert (ix.L-1)==4*19*3181*23780775097
leaf=set(primes(99))
for p,(a,fs) in sorted((int(k),v) for k,v in json.loads(Path('candidate41/lucas.json').read_text()).items()):
    assert prod(fs)==p-1 and set(fs)<=leaf
    assert pow(a,p-1,p)==1 and all(pow(a,(p-1)//q,p)!=1 for q in fs)
    leaf.add(p)
assert ix.L in leaf
s=Path('evidence/candidate41/proof.log').read_text()
assert 'inclusive upper bound='+str(ix.B) in s
v=int(re.search(r'^residue=(\d+)$',s,re.M)[1])
assert 0<v<ix.R2 and gcd(v,ix.R2)==1
print('index 41 input, Lucas chain, order witness and saved second gcd OK')

sys.path.insert(0,str(root/'fixed'))
from roots import vals, roots, fac1471
d,a,_=vals(1087)
p=385696638034150544760458636615201
assert a%p==0 and pow(d,(p-1)//2,p)==p-1
d,a,_=vals(1471)
sol=roots(1471,fac1471)
assert len(set(sol))==4 and all(0<r<a for r in sol)
for r,h in zip(sol,[2,5,2,3]):
    z,rem=divmod(r*r-d,a)
    assert rem==0 and z>h and z%h==0
print('1087 nonresidue and 1471 four excluded values OK')

def log(p):return (root/'evidence'/p).read_text()
for path,names in {
 'lean.log':['three_symmetric','four_symmetric','exclude_1087','exclude_1471','height61','above1500'],
 'index41-lean.log':['Index41.no_reciprocal_partner','Index41.exclude_index41'],
 'cf61/compile.log':['CF.branch0','height346'],
}.items():
    t=log(path)
    assert not any(word in t for word in ['sorryAx','error:','warning:'])
    for name in names:
        assert "'E307."+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in t
assert 'Height346 with --fresh' in log('cf61/replay.log')
assert 'Checks completed.' in log('lean.log')
assert 'BadLeaf rejected.' in log('negative.log') and 'BadWitness rejected.' in log('negative.log')
assert 'pairs=937097 possible=0' in log('plus213/gap.log')
assert 'X=7369147855 possible=0' in log('plus213/gap.log')
assert 'pairs=2410109 survivors=0' in log('plus213/independent.log')
assert 'right=5679540448 survivors=0' in log('plus213/independent.log')
assert '10^20 hits recovered 76816' in log('level61/final18.log')
assert "'fails ArithmeticTest': 3680589" in log('level61/final18.log')
with gzip.open('evidence/level61/u20.hit.gz','rt') as f:
    lines=f.read().splitlines()
    assert len(set(lines))==len(lines)==76817 and 'hits=76816' in lines[-1]
assert '1152921504606846915 2751463237 34829500291 119314312 0' in log('local1087.txt')
for doc in root.glob('*.md'):
    for href in re.findall(r'\[[^\]]+\]\(([^)]+)\)',doc.read_text()):
        if not href.startswith(('http:','https:','#')):
            assert (root/href).exists(),href
print('Saved logs and document links OK. Use check scripts for fresh Lean and search replays.')
