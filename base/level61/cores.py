"""Exact enumeration of all 59-prime cores whose mass is at least 2 - 2/10^20.
For fixed size the next smallest possible primes maximize the remaining mass.
The comparison in the recursion is integral and uses one common denominator.
"""
from math import prod,isqrt
from fractions import Fraction as F
from pathlib import Path
from collections import Counter
import sys

PS = [i for i in range(2,801) if all(i%d for d in range(2,isqrt(i)+1))]
NEED = 2 - F(2,10**20)
DEN = prod(PS)
WT = [DEN//p for p in PS]
PRE = [0]
for w in WT:
    PRE.append(PRE[-1]+w)
GOAL = (NEED.numerator * DEN + NEED.denominator-1) // NEED.denominator
assert F(PRE[58], DEN) + F(1,800) < NEED

def enumerate_sets():
    stack=[]
    def visit(start,k,m):
        if k==0:
            assert m>=GOAL
            yield tuple(stack)
            return
        for i in range(start,len(PS)+1-k):
            if m+PRE[i+k]-PRE[i]<GOAL:
                break
            stack.append(PS[i])
            yield from visit(i+1,k-1,m+WT[i])
            stack.pop()
    yield from visit(0,59,0)

def integer_data(W):
    D=prod(W)
    F0=sum(D//p for p in W)
    return D,F0

def main():
    dest=Path(__file__).resolve().parents[1]/'build/s61'
    dest.mkdir(parents=True,exist_ok=True)
    W=list(enumerate_sets())
    assert len(W)==len(set(W)) and W==sorted(W)
    (dest/'sets.txt').write_text(''.join(' '.join(map(str,L))+'\n' for L in W))
    T=[integer_data(L) for L in W]
    gap=min(F(n-2*d,d) for d,n in T)
    print('n, max prime, min gap:',len(W),max(x[-1] for x in W),float(gap))
    print('gap > 10^(-k) for k =',next(k for k in range(31) if gap*10**k>1))
    print('min and max product', min(d for d,n in T), max(d for d,n in T))
    print('common prefix lengths:',sorted(Counter(next(i for i in range(60) if i==59 or x[i]!=PS[i]) for x in W).items()))
    print('distinct prefixes',[(i,len({x[:i] for x in W})) for i in range(30,60)])
    print('number below 2:',sum(n<2*d for d,n in T))
    assert all(n>2*d for d,n in T)

if __name__=='__main__':
    main()
