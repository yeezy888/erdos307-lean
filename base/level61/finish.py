"""Reconstruct all projected candidates and test the three placements exactly.
No primality test for the tails is needed if none survives the integer equations.
"""
from math import prod,isqrt
from pathlib import Path
from collections import Counter
import sys
from cores import PS,integer_data,enumerate_sets
from targets import B,target

def solve_pair(G,H,Z):
    g,p=integer_data(G)
    h,q=integer_data(H)
    det=g*h-p*q
    if det<=0:
        return 'det',('bad sign',)*3
    # Check failure even of the weaker Lean predicate ArithmeticTest.
    assert q%g and p%h and ((h*h+g*q)%det or (g*g+h*p)%det)
    def together(a,b,n):
        if n%a or det%(a*a):
            return 'nonintegral'
        P=n//a
        S=det//(a*a)
        if S<2*Z or P<Z*Z:
            return 'small'
        disc=S*S-4*P
        if disc<0 or isqrt(disc)**2!=disc:
            return 'discriminant'
        u=(S-isqrt(disc))//2
        v=S-u
        if u<Z or u==v:
            return 'degenerate'
        raise AssertionError(('same-side candidate',a,b,u,v))
    if (h*h+g*q)%det or (g*g+h*p)%det:
        opp='nonintegral'
    else:
        u,v=(h*h+g*q)//det,(g*g+h*p)//det
        if min(u,v)>=Z and u!=v:
            raise AssertionError(('opposite candidate',G,H,u,v))
        opp='small'
    return 'positive',(opp,together(g,h,q),together(h,g,p))

def maskset(seq,m):
    assert 0<=m<2**len(seq)
    return {p for i,p in enumerate(seq) if (m>>i)&1}

def run(log,l,k,exp,require_full=True):
    A=prod(PS[:l])
    records=list(enumerate_sets())
    assert len(records)==49961
    text=Path(log).read_text().splitlines()
    headers=[x for x in text if x.startswith('L=')]
    assert len(headers)==1
    total=dict(item.split('=') for item in headers[0].split())
    assert int(total['L'])==l and int(total['K'])==k
    if require_full:
        assert int(total['rows'])==len(records)
        assert int(total['probes'])==sum(2**sum(p>PS[l+k-1] for p in W) for W in records)
    rows=[list(map(int,x.split()[1:])) for x in text if x.startswith('hit ')]
    assert len(rows)==int(total['hits'])==len(set(map(tuple,rows)))
    counts=Counter()
    for idx,pm,sm,j in sorted(rows):
        W=records[idx]
        I=maskset(PS[l:l+k],pm)|maskset([p for p in W if p>PS[l+k-1]],sm)
        J={p for p in PS[:l] if j%p}
        assert j==sum(A//p for p in J)
        G=I|J
        hi,lo,width,*_=target(W,l,exp)
        gap=hi*B+lo-j*B-sum(A*B//p for p in I)
        assert 0<=gap<=width
        if not G.issubset(W):
            counts['extra']+=1
            continue
        H=set(W)-G
        sign,fail=solve_pair(G,H,10**exp)
        counts[(sign,*fail)]+=1
        if len(rows)<50:
            print('row',idx,'split',len(G),len(H),sign,*fail)
    print('rows checked',total['rows'],'matches',len(rows),'cases',dict(counts))
    if require_full: print('No admissible placement at second-largest prime >= 10^'+str(exp))
if __name__=='__main__':
    if not __debug__: raise RuntimeError('assertions required')
    run(sys.argv[1],*map(int,sys.argv[2:5]),require_full='--sample' not in sys.argv)

