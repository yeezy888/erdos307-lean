"""Independent enumeration by omissions, prime-only second scan and exact windows."""
from itertools import accumulate
from math import gcd,prod,isqrt
from pathlib import Path
from fractions import Fraction as F
from subprocess import run
if not __debug__:
    raise RuntimeError("Assertions required")
import n56_verify_helpers as main
def prime(x):
    return x>=2 and all(x%t for t in range(2,isqrt(x)+1))
def alt(q):
    d=6*q
    target=F(d,5*q+6)
    low=target-F(2,20000)-target*target/100000
    p=[n for n in range(2,20001) if prime(n) and d%n]
    base=p[:56][::-1];extra=p[56:]
    U=prod(base)
    G=sum(F(1,t) for t in base)
    def subsets(A,i,k,prefix,score,add):
        if k==0:
            yield prefix,score
            return
        sign=1 if add else -1
        for j in range(i,len(A)-k+1):
            best=score+sign*sum(F(1,v) for v in A[j:j+k])
            if best<low:break
            yield from subsets(A,j+1,k-1,prefix*A[j],score+F(sign,A[j]),add)
    for h in range(1,57):
        top=sum(F(1,v) for v in extra[:h])
        if G+top-sum(F(1,v) for v in base[:h])<low:break
        for omitted,mass in subsets(base,0,h,1,G+top,False):
            for added,S in subsets(extra,0,h,1,mass-top,True):
                if S<target:
                    yield U//omitted*added,target-S,S
allsets=[]
lines=[]
for q in (5,7):
    A=sorted(alt(q))
    assert A==sorted(main.sets(q))
    print('Omission count matched',q,len(A),flush=True)
    for W,f,G in A:
        lo=max(20001,1//f+1)
        hi=5//f
        v=int(f*(1<<94))
        lines.append(f'{len(allsets)} {v>>64} {v%(1<<64)} {lo} {hi}\n')
        allsets.append((q,W,f,G))
proc=run([str(Path(__file__).resolve().with_name('n56_check'))],input=''.join(lines),text=True,capture_output=True,check=True)
print(proc.stderr.strip(),flush=True)
count=0
nonempty=0
residue=0
for row in proc.stdout.splitlines():
    idx,x=map(int,row.split())
    assert prime(x)
    q,W,f,G=allsets[idx]
    g=f-F(1,x)
    start=max(x+1,1//g+1)
    end=1//(g-F(1,1<<81))
    if start>end:continue
    nonempty+=1
    count+=end-start+1
    d=6*q
    a=5*q+6
    n=G.numerator*x+W
    b=W*x
    # For B=b*y and B'=n*y+b, the integer r+z requires
    # (d*b-a*n)*y == a*b mod d^2.
    if gcd(b,d)!=1:continue
    if gcd(d*b-a*n,d)!=1:continue
    y0=pow(d*b-a*n,-1,d*d)*a*b%(d*d)
    for y in range(start+(y0-start)%(d*d),end+1,d*d):
        residue+=1
        DD=(d*b*y-a*(n*y+b))**2-4*d**3*(n*y+b)
        assert DD<0 or isqrt(DD)**2!=DD
print('Exact nonempty ranges',nonempty,'pairs',count,'residue cases',residue,flush=True)
print('Passed')
