"""Check a missing-edge encoding by rational arithmetic and independent local sums."""
from pathlib import Path
from fractions import Fraction
from collections import Counter
from math import isqrt, prod
import sys
def parse(path):
    lines=path.read_text().strip().splitlines()
    assert len(lines)%3==0 and lines
    for i in range(0,len(lines),3):
        a,b,c=[s.split() for s in lines[i:i+3]]
        assert a[0]=='P' and b[0]=='Q' and c[0]=='F'
        yield [int(p) for p in a[1:]],[int(q) for q in b[1:]], [tuple(map(int,t.split(','))) for t in c[1:]]
def check(P,Q,F,local=True):
    assert len(P)==len(Q)>0
    n=len(P)+len(Q)
    assert len(set(P+Q))==n
    assert all(p>=2 and all(p%d for d in range(2,isqrt(p)+1)) for p in P+Q)
    ps,qs=set(P),set(Q)
    assert len(set(F))==len(F)>0
    assert all(p in ps and q in qs for p,q in F)
    deg=Counter(u for e in F for u in e)
    assert max(deg.values())<len(P)
    H=lambda A:sum(Fraction(1,p) for p in A)
    W=H(P)*H(Q)
    D=prod(P)*prod(Q)
    missing=sum(D//(p*q) for p,q in F)
    assert W-Fraction(missing,D)==1
    if local:
        adj={v:set() for v in P+Q}
        for p,q in F:adj[p].add(q);adj[q].add(p)
        for p in P+Q:
            op=qs if p in ps else ps
            assert sum(pow(q,-1,p) for q in op-adj[p])%p==0
        print(f"vertices={n} each_side={len(P)} primes={min(P+Q)}..{max(P+Q)}")
        print(f"edges={len(P)*len(Q)-len(F)} of {len(P)*len(Q)}, missing={len(F)}, maximum_missing_degree={max(deg.values())}")
        print("degree histogram",dict(sorted(Counter(deg[v] for v in P+Q).items())))
        print(f"full_mass≈{float(W):.12f}, retained_mass=1, local_congruences={n} PASS")
    return (n,len(F),max(deg.values()))
if __name__=='__main__':
    paths=list(map(Path,sys.argv[1:])) or sorted((Path(__file__).resolve().parents[1]/'evidence').glob('graph_*.txt'))
    assert paths and __debug__
    for path in paths:
        print(path.name)
        a=list(parse(path))
        for x in a[:-1]:check(*x,False)
        check(*a[-1])

