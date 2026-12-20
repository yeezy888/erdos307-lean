"""Exact integer/rational checks for the two-, three- and four-prime restrictions."""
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
E=10**6
assert S(ps[:58])<2 and len(ps)>500

# If a side has s=3 or 4 primes and largest prime g, the opposite product b
# is at most s*g^(s-1), and b >= (59-s)!. Hence g>10^12.
for side in (2,3,4):
    assert factorial(59-side)>side*10**(12*(side-1))

def exclude_small_mass(side,limit,cap):
    # S(P) <= cap+eps, so S((P union Q) minus {g}) >= x+1/x-eps.
    x=cap+eps
    assert x<1 and S(ps[:limit-1])<x+1/x-eps

exclude_small_mass(3,212,F(1,3)+F(1,5))
exclude_small_mass(4,69,F(1,3)+F(1,5)+F(1,7))
exclude_small_mass(4,68,F(1,2)+F(1,5)+F(1,7))
exclude_small_mass(4,68,F(1,2)+F(1,3)+F(1,317))
# For a three-prime P={2,p,g}, first exclude p>=17 using odd primes.
assert S(ps[1:209])<1/(F(1,2)+F(1,17)+eps)

all_counts=Counter()
def solve(A,B):
    # A = P minus {g}; B is an upper bound on the size of Q.
    d=prod(A)
    a=sum(d//u for u in A)
    target=F(d,a)
    assert F(d*d,a*factorial(55))<eps and F(d*d,a)<factorial(54)
    r=[q for q in ps if (d*a)%q]
    if B<=500:
        r=r[:600]
    else:
        r=r[:2*B+5]
    s=list(accumulate((F(1,q) for q in r),initial=F(0)))
    assert len(r)>2*B
    if s[B]<target-eps:
        return False
    m=next(i for i in range(B+1) if s[i]>=target-eps)
    assert B-m<=3 and s[m]>target and s[m-1]+F(B-m+1,E)+eps<target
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
                if impossible(U,G,H,X//Z):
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

exclude_small_mass(2,1417,F(1,3))
assert solve([2],1414)
exclude_small_mass(4,145,F(1,3)+F(1,5)+F(1,11))
assert solve([3,5,7],141)
cases3=[p for p in ps if 2<p<17 and solve([2,p],208)]
cases4=[p for p in ps if 3<p<317 and solve([2,3,p],64)]
assert cases3==[3]
assert cases4==[7,11,13,19,29,37,41,47,53,61,79,83]
print('All checks passed.',dict(all_counts))
