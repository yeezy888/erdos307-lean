"""Independent input for 10^18. Enumerate omissions instead of sorted prefixes,
and bracket by integer inequalities and binary search instead of isqrt.
The input disk format is (high64, low64, width, sorted core).
"""
import sys
from pathlib import Path
from math import prod
from fractions import Fraction as F
from itertools import accumulate

out=Path(__file__).resolve().parents[1]/'build/s61'
# Independent Eratosthenes sieve.
ok=bytearray([1])*801
for i in range(2,801):
    if ok[i]:
        for j in range(i*i,801,i):
            ok[j]=0
P=[p for p in range(2,801) if ok[p]]
T=10**18
N=1<<64
A=prod(P[:9])
assert A==223092870
C=A*N
def supports():
    D=prod(P)
    wt=[D//p for p in P]
    goal=(2*D*T-2*D+T-1)//T
    assert F(sum(wt[:58]),D)+F(1,800) < 2-F(2,T)
    # Losing missing small terms and buying the same number above 277.
    R=set(P[:59])
    spare=sum(wt[:59])-goal
    remove=P[58::-1]
    add=P[59:]
    # Cost p -> 1/p-1/281, q -> 1/281-1/q, with common denominator D.
    w0=D//281
    loss=[D//p-w0 for p in remove]
    gain=[w0-D//q for q in add]
    assert loss==sorted(loss) and gain==sorted(gain)
    def comb(v,c,k,b,i=0):
        if k==0:
            yield (),b
            return
        for j in range(i,len(v)+1-k):
            if c[j]*k>b:break
            for l,t in comb(v,c,k-1,b-c[j],j+1):
                yield (v[j],)+l,t
    records=[]
    for k in range(60):
        if sum(loss[:k])+sum(gain[:k])>spare:break
        for h,left in comb(remove,loss,k,spare-sum(gain[:k])):
            for x,_ in comb(add,gain,k,left+sum(gain[:k])):
                W=tuple(sorted((R-set(h))|set(x)))
                assert len(W)==59 and W[:37]==tuple(P[:37])
                records.append(W)
    assert len(records)==49961 and len(set(records))==len(records)
    return sorted(records)
def bracket(W):
    d=prod(W)
    n=sum(d//p for p in W)
    assert 2*d<n and 100*n<201*d
    K=d*C*C
    def f(z):return K-z*(n*C-d*z)
    def boundary(num,den):
        # Largest integer z on [0,C] for which f(z)/K > num/den.
        a,b=0,C
        limit=num*K
        while a+1<b:
            z=(a+b)//2
            if den*f(z)>limit:a=z
            else:b=z
        return a
    hi=boundary(0,1)+1
    lo=boundary(12,5*T)
    assert 0<=lo<hi<C and 2*d*hi<=n*C
    assert 5*T*f(lo)>12*K and f(hi)<=0
    # lo < C*x < hi. At most 50 terms suffer a round-down.
    target=hi-1
    width=target-lo+50
    assert width < 1<<52
    return target>>64,target%N,width,*W

def main():
    out.mkdir(parents=True,exist_ok=True)
    cores=supports()
    # If the primary core file is present, require identical order and elements.
    path=out/'sets.txt'
    if path.is_file():
        assert cores==[tuple(map(int,row.split())) for row in path.read_text().splitlines()]
    widths=[]
    with (out/'targets-9-18.txt').open('w') as f:
        for W in cores:
            record=bracket(W)
            print(*record,file=f)
            widths.append(record[2])
    print('core count',len(widths),'width range',min(widths),max(widths),'mean',sum(widths)//len(widths))
    print('probes',len(widths)*2**22,'average buckets',1+sum(widths)/len(widths)/2**36)
if __name__=='__main__':
    if not __debug__: raise RuntimeError('assertions required')
    main()
