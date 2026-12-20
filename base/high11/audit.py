#!/usr/bin/env python3
"""Independent integer envelope counts, lifting and terminal diagnostics."""
from fractions import Fraction as R
from math import isqrt, prod, gcd
from collections import Counter
from pathlib import Path
import re
root=Path(__file__).resolve().parent
PS=[p for p in range(2,250000) if all(p%d for d in range(2,isqrt(p)+1))]
H=[R(0)]
for p in PS[:75]:H.append(H[-1]+R(1,p))
r=R(1,797)+R(1,10**9)
assert H[62]-R(1,2)<2 and prod(PS[1:51])>2**310>11*(10**9-1)**10
assert H[58]+r+R(1,250000)<2 and H[53]+H[68]-H[62]+r<2
assert H[58]+R(1,797)+R(1,300001)+R(1,2**234)<2
assert H[53]+H[65]-H[59]+R(1,300001)+R(1,2**234)<2
assert H[60]+R(1,10**9)<R(2005911,10**6)
assert H[59]+r<R(2003606,10**6)
assert H[59]+r<min(x+1/x for x in (R(94,100)+r,R(1062,1000)))
assert max(2*3*29*796**7,2*3*92*128*796**6,2*21*36*90*796**6)<2**75

def count59(cut,scale,goal,base):
    weights=[scale//p for p in PS if p<cut]
    pref=[0]
    for w in weights:pref.append(pref[-1]+w)
    hist=Counter()
    def go(i,k,v,b):
        if not k:
            assert v>=goal
            hist[b]+=1
            return
        for j in range(i,len(weights)-k+1):
            if v+pref[j+k]-pref[j]<goal:break
            go(j+1,k-1,v+weights[j],b+int(j>=base))
    go(0,59,0,0)
    print("59-element unions",sum(hist.values()),"by extras",sorted(hist.items()))
    return sum(hist.values())
def nd(A):
    d=prod(A)
    return sum(d//p for p in A),d
def nonpositive():
    data=(root/'evidence/iexact.log').read_text()
    rows=0
    for row in data.splitlines():
        if not row.startswith('nonpositive '):continue
        left,right=row.split(' :')
        m,miss,sel=map(int,left.split()[1:])
        big=list(map(int,right.split()))
        G=[p for i,p in enumerate(PS[:59]) if m>>i&1]
        B=[p for i,p in enumerate(PS[:59]) if not ((m|miss)>>i&1)]
        for i,p in enumerate(big):(G if sel>>i&1 else B).append(p)
        assert (m&miss)==0 and len(G)==10 and len(B)==49
        a,d=nd(G);b,c=nd(B)
        assert d*c-a*b<=0
        rows+=1
    assert rows==3
    print("nonpositive terminal denominators",rows)
def planted():
    # A reduced-fraction example with a composite closing pair is used only
    # to test signs in the one-each equations. The empty block is allowed.
    from itertools import combinations
    n=0
    for i in range(1,5):
        for G in combinations(PS[:9],i):
            a,d=nd(G)
            for j in range(4):
                for B in combinations([p for p in PS[:9] if p not in G],j):
                    b,c=nd(B)
                    k=d*c-a*b
                    if k<=0:continue
                    num=d*d+c*a
                    if num%k or (c*c+d*b)%k:continue
                    t=num//k;z=(c*c+d*b)//k
                    U,W=nd(G+B)
                    assert (d**4+a*d*W)==t*((a*a+d*d)*W-a*d*U)
                    assert c*t==a*z+d and d*z==b*t+c
                    assert (R(a,d)+R(1,z))*(R(b,c)+R(1,t))==1
                    n+=1
    assert n>0
    print("planted terminal identities",n)
    # Check the mod-p^2 projection on an exact derivative B=N(P).
    n=0
    for G in combinations(PS[:19],5):
        a,d=nd(G)
        for p in G:
            assert (a*p-d)%(p*p)==0
            n+=1
    print("prime-square tests",n)
if __name__=="__main__":
    assert __debug__
    s=1<<50
    assert count59(250000,s,2*s-59-s//797-1-s//10**9-1,62)==1532310
    s=1<<61
    assert count59(797,s,2*s-(s+300000)//300001-64,59)==50481
    nonpositive()
    planted()
    print("OK")
