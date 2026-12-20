"""Exact check for Erdős 307 with at most 61 primes in total and five on one side.

Check the shorter cases with at most 56 primes in Q.
Uses the continued-fraction comparison with a variable reference set.
Run in ordinary Python 3.9+ without -O. Keep assertions enabled.
"""
from collections import Counter
from fractions import Fraction as F
from math import prod, isqrt, factorial
from itertools import accumulate

if not __debug__:
    raise RuntimeError("Python -O disables required checks.")

def prime(x):
    return x>=2 and all(x%j for j in range(2,isqrt(x)+1))
def S(L):
    return sum((F(1,q) for q in L),F(0))
from functools import lru_cache
@lru_cache(maxsize=8)
def CF(x):
    u,v=x.numerator,x.denominator
    largest=0
    while v:
        a,k=divmod(u,v)
        largest=max(largest,a)
        u,v=v,k
    return 2+largest

ps=[q for q in range(2,27000) if prime(q)]
eps=F(1,10**12)
E=1000000
assert S(ps[:58])<2 and len(ps)>500

all_counts=Counter()
def solve(A,B=56):
    # A is P without its largest prime, and B bounds the size of Q from above.
    d=prod(A)
    a=sum(d//u for u in A)
    target=F(d,a)
    assert F(d*d,a*factorial(55))<eps and F(d*d,a)<factorial(54)
    r=[q for q in ps if (d*a)%q]
    r=r[:600]
    s=list(accumulate((F(1,q) for q in r),initial=F(0)))
    assert len(r)>2*B
    if s[B]<target-eps:
        return False
    m=next(i for i in range(B+1) if s[i]>=target-eps)
    assert B-m<=3 and s[m]>target and s[m-1]+F(B-m+1,E)+eps<target, (A,m,float(target-s[m-1]))
    # At least m primes of Q are <= E. Take W to be all primes of Q <= E.
    T=r[:m]
    M=prod(T)
    counts=Counter()
    for n in range(m,B+1):
        j=B-n
        low=target-F(j+1,E)
        power=3**j
        for h in range(m+1):
            k=n-m+h
            assert m+k<len(r)
            if s[m-h]+s[m+k]-s[m]<low:
                break
            if k==0:
                assert h==0 and n==m and s[m]>target
                continue
            # Majorize reciprocals of the k extras using lower bound 1/E
            # and successive upper bounds 1/e_i. Fill largest first.
            X=1
            for i in range(k):
                gap=low-s[m-h]-(s[m+i]-s[m])-F(k-i-1,E)
                if gap<=F(1,E):
                    X*=E**(k-i)
                    break
                if gap<=F(1,r[m+i]):
                    X=(X*E**(k-i-1))//gap+1
                    break
                X*=r[m+i]
            else:
                assert False,'The preceding mass test should have failed.'

            def impossible(U,G,H,Y):
                # Reference set R has product U, sum G.
                # H and Y bound the products of R minus W and W minus R.
                counts['tests']+=1
                C=CF(G-target)
                return a*U>d*d*C*(4*C)**((power-1)//2)*H**2*(H*Y)**power

            def visit(w,u,l,v,U,G,Z):
                # Remaining w omissions belong to T[:u], l extras to r[v:].
                assert 0<=w<=u and v+l<len(r)
                if G-(s[u]-s[u-w])+(s[v+l]-s[v])<low:
                    return False
                H=prod(T[u-w:u])
                if w==0 and l==0:
                    raise AssertionError("unexpected leaf")
                elif impossible(U,G,H,X//Z):
                    counts['closed']+=1
                elif w>0 and (l==0 or h-w<=k-l):
                    for i in range(u-1,w-2,-1):
                        q=r[i]
                        if not visit(w-1,i,l,v,U//q,G-F(1,q),Z):
                            break
                else:
                    assert l>0,(A,n,h,'unresolved branch')
                    for i in range(v,len(r)-l):
                        q=r[i]
                        if not visit(w,u,l-1,i+1,U*q,G+F(1,q),Z*q):
                            break
                    else:
                        raise AssertionError('Need a longer prime table.')
                return True
            visit(h,m,k,m,M,s[m],1)
    print(A,'m =',m,dict(counts),flush=True)
    all_counts.update(counts)
    return True



assert S(ps[:63])<(F(1,3)+F(1,5)+F(1,7)+F(1,11)+eps)+1/(F(1,3)+F(1,5)+F(1,7)+F(1,11)+eps)-eps
assert 5*10**48<factorial(54)
for q in (5,7,11,13):
    d=6*q
    T=F(d,5*q+6)
    eligible=[p for p in ps if d%p]
    assert S(eligible[:55])+F(1,20000)<T-2*T*T/200000
    if q in (11,13):assert S(eligible[:56])<T-2*T*T/200000
assert F(3*10**111)>10**6*10**5*(2*10**8)**3
for p,q,limit in [(3,17,1423),(3,19,149),(3,23,67),(3,29,41),(3,31,37),(5,7,23)]:
    for r in ps:
        if q<r<limit:solve([2,p,q,r])
print('Passed.',dict(all_counts))
