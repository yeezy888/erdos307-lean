# Enumerate EVERY set S of exactly 59 primes with sum(1/p) > 2 and test the
# necessary criterion: E-2n and E+2n both perfect squares (n=prod S, E=sum n/s).
from fractions import Fraction as F
from math import isqrt, prod
import time, sys
sys.setrecursionlimit(10000)
def primes_upto(b):
    s=bytearray([1])*(b+1); s[0:2]=b'\x00\x00'
    for i in range(2,int(b**.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(b+1) if s[i]]
PR=primes_upto(2000)
T=PR[:59]; assert T[-1]==277
delta=sum(F(1,p) for p in T)-2; dl=float(delta)
AP=[p for p in PR if 277<p<794]          # every added prime is < 794 (see writeup)
Td=sorted(T,reverse=True)                  # removal candidates, smallest 1/p first
EPS=1e-12
def A_sets(m,tau,start=0,cur=0.0,acc=()):
    # yield m-subsets of AP (ascending) with sum 1/a > tau
    if m==0:
        if cur>tau-EPS: yield acc
        return
    for i in range(start,len(AP)-m+1):
        best=cur+sum(1.0/a for a in AP[i:i+m])
        if best<=tau-EPS: break             # larger a only lowers the sum
        yield from A_sets(m-1,tau,i+1,cur+1.0/AP[i],acc+(AP[i],))
def D_sets(m,bound,start=0,cur=0.0,acc=()):
    # m-subsets of T with sum 1/d < bound
    if m==0:
        if cur<bound+EPS: yield acc,cur
        return
    for i in range(start,len(Td)-m+1):
        low=cur+sum(1.0/d for d in Td[i:i+m])
        if low>=bound+EPS: break
        yield from D_sets(m-1,bound,i+1,cur+1.0/Td[i],acc+(Td[i],))
def test(S):
    n=prod(S); E=sum(n//s for s in S)
    a,b=E-2*n,E+2*n
    return isqrt(a)**2==a and isqrt(b)**2==b
t=time.time(); total=1; hits=[]
if test(T): hits.append("T")
Tset=set(T)
for m in range(1,10):
    Amax=sum(1.0/a for a in AP[:m]); cnt=0
    for D,sD in D_sets(m,dl+Amax):
        for A in A_sets(m,sD-dl):
            S=sorted((Tset-set(D))|set(A))
            if sum(F(1,s) for s in S)<=2: continue   # exact recheck
            cnt+=1
            if test(S): hits.append((D,A))
    print("m=%d: %d sets with h>2"%(m,cnt),flush=True); total+=cnt
    if cnt==0: break
print("TOTAL 59-prime sets with h>2:",total,"| criterion hits:",hits,"| %.1fs"%(time.time()-t))
