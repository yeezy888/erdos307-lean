#!/usr/bin/env python3
"""Small independent arithmetic checks. Nothing here is imported by the Lean proof."""
from collections import Counter
from math import gcd, isqrt, prod
from array import array
from pathlib import Path
import hashlib, random, re

def jacobi(a,n):
    assert n>0 and n%2
    a %= n
    v=1
    while a:
        while not a%2:
            a//=2
            if n%8 in (3,5): v=-v
        if n%4==a%4==3: v=-v
        a,n=n%a,a
    return v if n==1 else 0

def factors(n,spf):
    ans={}
    while n>1:
        p=spf[n]
        n//=p
        ans[p]=ans.get(p,0)+1
    return ans

def val(n,p):
    assert n
    v=0
    while not n%p:
        n//=p
        v+=1
    return v

def check(limit=1_000_000):
    spf=array('I',range(limit+1))
    for p in range(2,isqrt(limit)+1):
        if spf[p]==p:
            for i in range(p*p,limit+1,p):
                if spf[i]==i: spf[i]=p
    der=array('Q',[0])*(limit+1)
    by_shift={}
    counts=Counter()
    tests=Counter()
    records={}
    for n in range(1,limit+1):
        if n>1:
            p=spf[n]; m=n//p
            der[n]=p*der[m]+m           # directly by the product rule
        f=factors(n,spf)
        if any(e>=p for p,e in f.items()): continue
        c=int(der[n])-n
        assert c and all(val(abs(c),p)+1==e for p,e in f.items())
        d=prod(f)
        assert der[n]==sum(e*(n//p) for p,e in f.items())
        if n==d and n%2:
            j=jacobi(int(der[n]),n)
            assert (1+n*(der[n]-1)+2*(1-j)-len(f))%8==0
            tests['odd squarefree counts']+=1
        if n!=d: tests['regular nonsquarefree']+=1
        tests['regular']+=1
        if c in by_shift:
            for m in by_shift[c]:
                z=gcd(d,m)
                assert z*z and (n-m)%(z*z)==0
                tests['paired inputs']+=1
                if z>1: tests['nontrivial shared products']+=1
            by_shift[c].append(n)
        else: by_shift[c]=[n]
        counts[c]+=1
        if abs(c)<=300:
            records.setdefault(c,[]).append(n)
        if abs(c)<30000 or n%127==0:
            ds=[1]
            for p in f: ds += [z*p for z in ds]
            ds.sort()
            assert ds[-1]==d
            J=max(1,sum(f.values()))
            for a,b in zip(ds,ds[1:]):
                assert b<=max(2*abs(c),2*J*(a+1))
                tests['divisor gaps']+=1
    for c,count in counts.items():
        J=limit.bit_length()
        t=isqrt(2*J*limit)
        assert count<=max(t+4*J,2*abs(c))+t
    tests['distinct nonempty shifts']=len(counts)
    assert records[-1]==[1,2,6,42,1806,47058]
    assert records[1]==[30,858,1722,66198]
    rng=random.Random(307)
    for _ in range(50000):
        c=rng.choice(tuple(records))
        L=rng.randrange(0,limit+1)
        X=rng.randrange(0,limit-L+1)
        J=max(1,(L+X).bit_length())
        t=isqrt(2*J*X)
        assert sum(L<=i<=L+X for i in records[c])<=max(t+4*J,2*abs(c))+t
        tests['short intervals']+=1
    for q in range(1,201,2):
        for m in range(1,201,2):
            H=q+2; U=H*m-2; V=U+4
            if gcd(q,U*V)!=1: continue
            for e in (0,1):
                for x,y,k in ((U,q*(m-1)+e*U,(-1)**(q//2)-1+e),
                              (V,q*(m+1)-e*V,(-1)**(q//2)+1-e)):
                    assert (1+x*(y-1)+2*(1-jacobi(y,x))-k)%8==0
                    tests['formal block substitutions, not solutions']+=1
    print("Limit",limit)
    print("c=-1",records[-1])
    print("c=+1",records[1])
    for k in sorted(tests): print(k,tests[k])
    print("Finite independent checks passed.")
if __name__=='__main__':
    if not __debug__: raise RuntimeError("Run without -O.")
    check()
