"""Independent tests for signed square-layer identities. No Lean input files."""
from math import isqrt,log2,gcd,prod
from collections import Counter
from array import array
from itertools import product
from random import Random
from fractions import Fraction
N=10**6
spf=array("I",range(N+1))
for p in range(2,isqrt(N)+1):
    if spf[p]!=p: continue
    for x in range(p*p,N+1,p):
        if spf[x]==x: spf[x]=p

def fs(n):
    ps=[]
    while n>1:
        p=spf[n]; ps.append(p); n//=p
    return ps

def sq(t):
    return t>0 and isqrt(t)**2==t
der=array("Q",[0])*(N+1)
free=bytearray(N+1);free[1]=1
members=[1]
for n in range(2,N+1):
    p=spf[n];q=n//p
    der[n]=q+p*der[q]   # Leibniz
    free[n]=free[q] and q%p!=0
    if free[n]:
        members.append(n)
        assert der[n]==sum(n//r for r in fs(n)) and gcd(n,der[n])==1
print("Squarefree integers tested by two derivative formulae",len(members))
for c in [-2,-1,0,1,2,3,7]:
    hits=[n for n in members if (c!=0 or n!=spf[n]) and sq(der[n]+c*n)]
    print("c=%+2d count=%6d first"%(c,len(hits)),hits[:8])
    if c==-2: assert hits==[]
    if c==-1: assert 30 in hits
    if c==0: assert 6 not in hits
    if c==2: assert hits

T=10
small=big=0
good=0
for n in members:
    P=fs(n)
    p=P[-1] if P else 1
    if p>T**4:
        big+=1
        u=n//p
        assert u<=T*T
        for c in (-2,-1,0,1,2):
            if c==0 and u==1: continue
            slope=der[u]+c*u
            assert slope and der[n]+c*n==slope*p+u
            if sq(der[n]+c*n): good+=1
    else:
        small+=1
        if n<T**2: u=1
        elif p>=T**2: u=p
        else:
            u=1
            for r in P:
                u*=r
                if u>=T*T:break
        v=n//u
        assert u*v==n and max(u,v)<=T**4
        assert der[n]==u*der[v]+v*der[u]
print("Factor split",small,"large prime removals",big,"actual positive-square recoveries",good)
assert small+big==len(members)

P=[p for p in range(3,45) if spf[p]==p]
def chi(t,p):
    a=pow(t%p,(p-1)//2,p)
    return -1 if a==p-1 else a
def slope(u,p):return der[u]*pow(u,-1,p)%p if u%p else 0
A=members[:79]
B=members[20:141]
bip=0
found=0
for c in [-2,-1,0,1,2]:
    tab={}
    for p in P:
        tab[p]=[]
        for u,v in product(A,B):
            val=v*der[u]+u*der[v]+c*u*v
            z=chi(u,p)*chi(v,p)*chi(slope(u,p)+slope(v,p)+c,p)
            assert z==(chi(val,p) if (u*v)%p else 0)
            if sq(val):
                assert z==int(u*v*isqrt(val)%p!=0)
                found+=1
            tab[p].append(z)
    for p,q in product(P,repeat=2):
        def energy(L):
            f=Counter((slope(u,p),slope(u,q)) for u in L)
            return sum(y*y for y in f.values())
        ea=energy(A);eb=energy(B)
        vv=sum(x*y for x,y in zip(tab[p],tab[q]))
        assert vv*vv<=p*q*ea*eb
        assert 2*len(A)*len(B)*abs(vv)<=max(p,q)*(len(B)**2*ea+len(A)**2*eb)
        bip+=1
print("Rectangular character estimates",bip,"nonvacuous square-symbol tests",found)
assert found>0

# Audit the minus and plus sign under a positive minus value on the primorial support.
first=[p for p in range(2,350) if spf[p]==p][:59]
u=prod(first[::2]);v=prod(first[1::2])
a=sum(u//p for p in first[::2]);b=sum(v//p for p in first[1::2])
assert a*v+u*b>2*u*v
cnt=0
for c in [-2,2]:
    val=a*v+u*b+c*u*v
    assert val==sum((u*v)//p for p in first)+c*u*v
    for p in range(281,2000,2):
        if spf[p]!=p: continue
        assert chi(val,p)==chi(u,p)*chi(v,p)*chi(a*pow(u,-1,p)+b*pow(v,-1,p)+c,p)
        cnt+=1
print("Positive primorial values, character comparisons",cnt,"not assumed to be squares")
print("All exact checks passed.")

