"""Integer and rational verification for the two tails of Q at level 63."""
from fractions import Fraction as F
from math import prod,isqrt,gcd
from itertools import accumulate
from pathlib import Path
from subprocess import run,PIPE
from collections import Counter
if not __debug__:
    raise RuntimeError("Assertions required.")
P=[n for n in range(2,20001) if all(n%i for i in range(2,isqrt(n)+1))]
def C(t):
    a,b=t.as_integer_ratio()
    largest=1
    while b:
        q,u=divmod(a,b)
        largest=max(largest,q)
        a,b=b,u
    return largest+2

def sets(q):
    d=6*q
    a=5*q+6
    T=F(d,a)
    L=T-F(2,20000)-2*T*T/200000
    ps=[p for p in P if d%p]
    K=1<<100
    B=[K//p for p in ps]
    S=list(accumulate(B,initial=0))
    lo=int(L*K)
    hi=int(T*K)
    arr=[]
    def dfs(n,i,m,W):
        if n==0:
            if lo<=m+56 and m<=hi:
                G=F(sum(W//t for t in arr),W)
                f=T-G
                if 0<f<=T-L:yield (W,f,G)
            return
        while i+n<=len(ps) and m+S[i+n]-S[i]+56>=lo:
            arr.append(ps[i])
            yield from dfs(n-1,i+1,m+B[i],W*ps[i])
            arr.pop()
            i+=1
    yield from dfs(56,0,0,1)

