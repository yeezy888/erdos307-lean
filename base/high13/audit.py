#!/usr/bin/env python3
"""Exact bounds, interval tests and independent support counts for 13+48 and 14+47."""
from fractions import Fraction as R
from math import isqrt, prod, gcd
from collections import Counter
from pathlib import Path
import re
root=Path(__file__).resolve().parent
PS=[p for p in range(2,250000) if all(p%d for d in range(2,isqrt(p)+1))]
H=[R(0)]
for p in PS[:75]:H.append(H[-1]+R(1,p))
r=R(1,797)+R(1,10**7)
assert H[62]-R(1,2)<2 and prod(PS[1:49])>2**294>13*(10**7-1)**12
assert H[58]+r+R(1,250000)<2 and H[53]+H[68]-H[62]+r<2
assert H[58]+R(1,797)+R(1,1000001)+R(1,2**217)<2
assert H[53]+H[65]-H[59]+R(1,1000001)+R(1,2**217)<2
assert H[60]+R(1,10**7)<R(2005911,10**6)
assert H[59]+r<R(2003607,10**6)
assert H[59]+r<min(x+1/x for x in (R(94,100)+r,R(1062,1000)))
assert prod(PS[:47])>2**279>14*(10**6-1)**13
assert H[60]+R(1,10**6)<min(x+1/x for x in (R(9255,10000),R(1081,1000)))
assert 17000000*10**56*R(1081,1000)<2**279
assert prod(PS[:52])>72000*2**302 and prod(PS[:53])>17000000*2**302
assert H[52]+R(1,10**7)+R(24494,10**6)<2
assert 240*72000>=17000000
c=R(279,5)
for p in range(1,797):
    assert p <=241*(1+c*max(0,R(1,241)-R(1,p)))**8
assert 72000*241**8*(1+c*(R(1,241)-R(24494,8*10**6)))**64 < R(92,100)*2**85
assert R(92,100)*R(1081,1000)<1 and 2**170<2**217
assert 6*2**276+6*2**246+1<2**279
assert 787**13 < 2**127 and 13*787**12 < 2**127

def starts(size,even):
    depth=4 if even else 6
    candidates=PS[:138]
    best=(0,())
    def go(i,S,v,d):
        nonlocal best
        if len(S)==depth:
            best=max(best,(d,S));return
        for j in range(i,len(candidates)):
            p=candidates[j]
            if v+R(size-len(S),p) <= R(925,1000):break
            go(j+1,S+(p,),v+R(1,p),d*p)
    if even:go(1,(2,),R(1,2),2)
    else:go(1,(),R(0),1)
    assert best[0]<=(72000 if even else 17000000)
    print("prefix proof cross-check",size,best)

def heads(size,even):
    pr=PS[:62];s=1<<50
    w=[s//p for p in PS[:75]]
    depth=size-6
    found=[]
    def go(i,k,v,d):
        if not k:
            found.append(d);return
        for j in range(i,len(pr)-k+1):
            if v+sum(w[j:j+k+6])<940*s//1000-12:break
            if v+w[j]<=1062*s//1000+1:go(j+1,k-1,v+w[j],d*pr[j])
    if even:go(1,depth-1,s//2,2)
    else:go(1,depth,0,1)
    assert max(found)<50000000 and len(found)==(8073 if even else 59)
    print("anchor cross-check",len(found),max(found))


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
def nonpositive(directory,name,size):
    data=(root.parent/directory/'evidence'/(name+'.log')).read_text()
    rows=0
    for row in data.splitlines():
        if not row.startswith('nonpositive '):continue
        left,right=row.split(' :')
        m,miss,sel=map(int,left.split()[1:])
        big=list(map(int,right.split()))
        G=[p for i,p in enumerate(PS[:59]) if m>>i&1]
        B=[p for i,p in enumerate(PS[:59]) if not ((m|miss)>>i&1)]
        for i,p in enumerate(big):(G if sel>>i&1 else B).append(p)
        assert (m&miss)==0 and len(G)==size and len(B)==59-size
        a,d=nd(G);b,c=nd(B)
        assert d*c-a*b<=0
        rows+=1
    assert "range " in data
    if "range " in data:
        totals=re.search(r"integral-window (\d+) positive (\d+) survivors (\d+)",data)
        c,s,z=map(int,totals.groups())
        assert z==0 and c-s==rows
    print(directory,name,"recovered nonpositive terminal denominators",rows)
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
def finecheck():
    from random import Random
    rnd=Random(307)
    L=1<<61;F=1<<29
    n=0
    for _ in range(6000):
        u=rnd.randrange(2*L-10**12,2*L+10**15)
        v=rnd.randrange(94*L//100,106*L//100)
        x=v-L
        a,b=rnd.randrange(13*F),rnd.randrange(59*F)
        r=int(float(x)*float(x)/v)
        rem=x*x-r*v
        assert abs(rem)<=16*v
        w=v*F+a
        z=rem*F*F+(2*x-r)*F*a+a*a
        gap=(2*L-u+r)*F-b+(1 if z>=0 else -1)*(abs(z)//w)
        actual=R(w)+R((L*F)**2,w)-u*F-b
        assert abs(gap-actual)<1
        n+=1
    for t in [1000001,1000033,10**10,10**18,10**60,10**120]:
        for scale in (L,L*F):
            for dev in range(-95,96):
                g=scale//t+dev
                if g>192:
                    q,rem=divmod(scale,g)
                    assert min(rem,g-rem)<=96*(q+1)
    print("exact fractional refinement checks",n)

if __name__=="__main__":
    assert __debug__
    s=1<<50
    assert count59(250000,s,2*s-59-s//797-1-s//10**7-1,62)==1533005
    s=1<<61
    assert count59(797,s,2*s-(s+1000000)//1000001-64,59)==50108
    starts(12,True);starts(13,False)
    heads(11,True);heads(12,False)
    nonpositive("high13","ifirst",12)
    nonpositive("high13","irest",12)
    nonpositive("high14","iall",13)
    finecheck()
    planted()
    print("OK")

