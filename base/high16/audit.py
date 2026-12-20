#!/usr/bin/env python3
"""Recompute the constants for 16+45 and the nonpositive exact denominators.
This does not re-run the full C++ searches. Run ./high16/replay.sh for those.
"""
from pathlib import Path
from runpy import run_path
from fractions import Fraction as R
from math import prod, gcd
from random import Random
import re
here=Path(__file__).resolve().parent
base=run_path(str(here.parent/'high13'/'audit.py'))
PS,H=base['PS'],base['H']
def w(p):
    return 1000000//p+1

def prefix():
    found=[]
    def go(i,n,v,d):
        if not n:
            found.append(d)
            return
        assert v+(n+9)*w(160)<=925000
        for j in range(i,len(PS)):
            p=PS[j]
            if v+(n+9)*w(p)<=925000:break
            assert p<160
            go(j+1,n-1,v+w(p),d*p)
    go(1,6,0,1)
    assert max(found)<=10**7
    print('six-prime prefixes',len(found),'maximum product',max(found))
    r=R(1,797)+R(1,10**7)
    assert prod(PS[:45])>2**264>16*(10**5-1)**15
    assert prod(PS[:60])>2**383
    assert H[62]-R(1,2)<2
    assert H[60]+R(1,10**5)<R(2005920,10**6)
    assert R(2005920,10**6)<min(x+1/x for x in [R(9255,10000),R(1081,1000)])
    assert R(1081,1000)*10**77<2**264
    assert H[59]+r<min(x+1/x for x in [R(94,100)+r,R(1062,1000)])
    assert H[58]+r+R(1,250000)<2 and H[53]+H[68]-H[62]+r<2
    assert H[58]+R(1,797)+R(1,1000001)+R(1,2**200)<2
    assert H[53]+H[65]-H[59]+R(1,1000001)+R(1,2**200)<2
    assert H[59]+R(1,1000001)+R(1,2**200)<R(2003,1000)
    assert min(x+1/x for x in [R(94,100)+R(15,2**61),R(1062,1000)])>R(2003,1000)

def anchors():
    L=2**50;wt=[L//p for p in PS[:76]]
    found=[]
    def go(i,k,v,d):
        if not k:
            found.append(d);return
        for j in range(i,63-k):
            if v+sum(wt[j:j+k+7])<940*L//1000-14:break
            if v+wt[j]<=1062*L//1000+1:go(j+1,k-1,v+wt[j],d*PS[j])
    go(1,7,0,1)
    assert len(found)==639 and max(found)==95704455
    assert 75*max(found)**2<2**63 and 250000**3<2**63
    print('seven-prime anchors',len(found),'maximum product',max(found))

def prices():
    def price(p):
        e=(p**100).bit_length()
        u=max(0,10000*e+75*w(p)-8220000) if 3<=p<797 else 0
        return u+580*w(p)
    assert min(map(price,PS[:60]))>=2250000
    assert max(map(price,PS[60:138]))<=2250000
    assert PS[138]==797 and 580*w(797)<2250000
    total=sum(map(price,PS[:60]))
    assert total==1200736475
    assert 4*655*580>R(12327,10)**2
    assert (total+15*8220000-10**6*(R(12327,10)-R(655,10**7)))//10000==9133
    assert 3**100*2**9133<(2*2**92)**100
    assert 4*2**184*2**200<9*2**383*R(925,1000)
    assert 2**184<2**200
    assert 6*2**293+6*2**246+1<2**296
    print('price ceiling',total,'sum of bits <= 9133')

def progressions():
    # Compare both congruence progressions to direct divisor filtering at small scales.
    rng=Random(20261216)
    rows=0
    for _ in range(4000):
        e,f=rng.randrange(-40,41),rng.randrange(-40,41)
        if gcd(e,f)!=1 or min(abs(f),abs(f-e))<=1:continue
        J=rng.randrange(7);C=rng.randrange(1,10000);G=2**8
        for k in (abs(f),abs(f-e)):
            expected=any(C%g==0 and min(e*g%k,-e*g%k)<=J for g in range(1,G))
            got=k<G and C%k==0
            w=pow(e,-1,k)
            for j in range(1,J+1):
                for u in (j*w%k,k-(j*w%k)):
                    for g in range(u or k,G,k):
                        if C%g==0:got=True
            assert expected==got
            rows+=1
    print('short progressions vs direct test',rows)

if __name__=='__main__':
    assert __debug__
    prefix();anchors();prices();progressions()
    s=1<<50
    assert base['count59'](250000,s,2*s-59-s//797-1-s//10**7-1,62)==1533005
    s=1<<61
    assert base['count59'](797,s,2*s-(s+1000000)//1000001-64,59)==50108
    base['nonpositive']('high16','iall',15)
    for name,terms in [
        ('reverse',['cut 797 rows 1533005 max 194101','anchors 639','subset 66 survivors 0']),
        ('iall',['range 0 50108','survivors 0']),
        ('f1000000',['supports 4409318834','exceptions 0'])]:
        data=(here/'evidence'/(name+'.log')).read_text()
        assert 'CHECK' not in data
        assert all(x in data for x in terms)
    print('OK')

