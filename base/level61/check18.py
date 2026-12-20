"""Exact reconstruction of 10^18 hits. Accept no missing/partial run.
If --cross is requested, every 10^20 hit must be recovered by its actual split,
although the integer projections use different scales, masks and windows.
"""
import sys
from pathlib import Path
from math import prod
from collections import Counter,defaultdict
from hashlib import sha256
from itertools import groupby
from alt_bounds import A, P, T, N, C, out, bracket, supports
def codes(count):
    a=prod(P[:count])
    vals={sum(a//P[i] for i in range(count) if m>>i&1):m for m in range(1<<count)}
    assert len(vals)==1<<count
    return vals
def read(path):
    with Path(path).open() as f:
        for line in f:
            if line.startswith('hit '):
                i,a,b,j=map(int,line.split()[1:])
                yield (i,a,b,j)
            else:
                yield (-1,dict(t.split('=') for t in line.split()),0,0)
def reference(path):
    # Canonical bit numbers in the sorted W, independent of either partition.
    lookup=codes(10)
    result=set()
    header=None
    for i,a,b,j in read(path):
        assert header is None
        if i==-1:
            header=a
            continue
        result.add((i,(b<<37)|(a<<10)|lookup[j]))
    assert len(result)==int(header['hits']) and int(header['rows'])==49961
    return result
def run(path,cross=False):
    W=supports()
    prev=reference(out/'u20.hit') if cross else set()
    previous_count=len(prev)
    lift=codes(9)
    hashes={}
    checks=Counter()
    sizes=Counter()
    summary=None
    for i,rows in groupby(read(path),key=lambda t:t[0]):
        assert summary is None
        if i==-1:
            (_,summary,_,_),=rows
            break
        assert 0<=i<len(W) and i not in hashes
        w=W[i]
        D=prod(w)
        F=sum(D//p for p in w)
        high,low,width,*_=bracket(w)
        target=high*N+low
        weights=[C//p for p in w]
        masks=set()
        for _,a,b,j in rows:
            assert 0<=a<1<<28 and 0<=b<1<<22
            z=(b<<37)|(a<<9)|lift[j]
            assert z not in masks
            masks.add(z)
            prev.discard((i,z))
            g,p,total=1,0,0
            m=z
            while m:
                flag=m&(-m)
                t=flag.bit_length()-1
                m-=flag
                y=w[t]
                total+=weights[t]
                g,p=g*y,p*y+g
            assert 0<=target-total<=width
            h=D//g
            q=(F-p*h)//g
            assert g*h==D and p*h+g*q==F
            det=D-p*q
            checks['matches']+=1
            if det<=0:
                checks['nonpositive']+=1
                continue
            if 5*det*T>12*D:checks['outside']+=1
            else:checks['window']+=1
            if not(q%g and p%h and ((h*h+g*q)%det or (g*g+h*p)%det)):
                raise ArithmeticError(('inspect split',i,z))
            checks['fails ArithmeticTest']+=1
            sizes[z.bit_count()]+=1
        hashes[i]=sha256(b''.join(m.to_bytes(8,'little') for m in sorted(masks))).digest()
    assert int(summary['rows'])==49961 and int(summary['probes'])==49961*(1<<22)
    assert int(summary['L'])==9 and int(summary['K'])==28
    assert checks['matches']==int(summary['hits'])
    assert checks['fails ArithmeticTest']+checks['nonpositive']==checks['matches']
    assert not prev,('lost matches',len(prev))
    empty=sha256(b'').digest()
    digest=sha256(b''.join(hashes.get(i,empty) for i in range(49961))).hexdigest()
    print('rows',summary['rows'],'probes',summary['probes'],'rows with matches',len(hashes))
    print('counts',dict(sorted(checks.items())))
    print('mask-set SHA256',digest)
    if cross:print('10^20 hits recovered',previous_count)
    print('No split satisfies the required conditions at second-largest prime >= 10^18.')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    run(sys.argv[1], '--cross' in sys.argv)
