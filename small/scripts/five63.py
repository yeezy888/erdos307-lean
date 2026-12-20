"""Exact check for Erdős 307 with 63 primes in total and five on one side.

The first triples (2, 3, 5) and (2, 3, 7) are handled in scripts/five/.
Uses the continued-fraction comparison with a variable reference set.
Run in ordinary Python 3.9+ without -O. The finite search takes several minutes.
"""
from collections import Counter
from fractions import Fraction as F
from math import prod, isqrt, factorial, gcd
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
RMAX=20000
assert S(ps[:58])<2 and len(ps)>500

T=S(ps[:62]);eps=F(1,10**12)
assert S(ps[1:64])<2 and factorial(58)>5*10**48
def bad(x):
 x+=eps
 return x<1 and x+1/x>T+eps
cases=[]
for p in ps[1:]:
 if bad(F(1,2)+F(3,p)):break
 for q in ps:
  if q<=p:continue
  if bad(F(1,2)+F(1,p)+F(2,q)):break
  for r in ps:
   if r>q and bad(F(1,2)+F(1,p)+F(1,q)+F(1,r)):
    cases.append((p,q,r))
    break
  else:cases.append((p,q,None))
 else:raise AssertionError()
else:raise AssertionError()
assert cases == [(3,5,None), (3,7,None), (3,11,None), (3,13,None),
                 (3,17,1423), (3,19,149), (3,23,67), (3,29,41),
                 (3,31,37), (5,7,23)]
print("Mass classification",cases,flush=True)


def high(q,T=RMAX):
 d=6*q;a=5*q+6; R=F(d,a); L=R-2*R*R/T
 P=[p for p in ps if d%p]
 assert sum((F(1,p) for p in P[:57]),F(1,P[-1]))<L
 D=d*d
 c=next(w for w in range(D) if all((w-p)%(p*p)==0 for p in (2,3,q)))
 # q_last ≡ inv(c−S(prefix)) modulo D
 B=10**30;S=list(accumulate((B//p for p in P),initial=0))
 lo=B*L.numerator//L.denominator; hi=B*R.numerator//R.denominator
 inv=[pow(p,-1,D) for p in P];pset=set(P)
 n=trials=hits=0
 prefix=[]
 def rec(i,k,s,t):
  nonlocal n,trials,hits
  if k==1:
   n+=1
   if gcd(c-t,D)!=1:return
   z=pow(c-t,-1,D)
   while z<=P[-1]:
    if z>=P[i] and z in pset and lo<=s+B//z+58 and s+B//z<=hi:
     hits+=1
     Q=prefix+[z]
     W=prod(Q);Dq=sum(W//v for v in Q)
     assert Dq%d==0
     X=Dq//d
     assert (W-a*X)%d==0
     Y=(W-a*X)//d
     det=Y*Y-4*X
     assert det<0 or isqrt(det)**2!=det
    z+=D
    trials+=1
   return
  while i+k<=len(P) and s+S[i+k]-S[i]+58>=lo:
   prefix.append(P[i])
   rec(i+1,k-1,s+B//P[i],(t+inv[i])%D)
   prefix.pop()
   i+=1
 rec(0,58,0,0)
 print('high',q,'prefixes',n,'checks',trials,'hits',hits,flush=True)

for q in (11,13):high(q)

all_counts=Counter()
def solve(A,B=58):
    # A is P without its largest prime, and B is the size of Q.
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
                    if G>=target:return True
                    if j==0:
                        assert (target-G)*a*U!=d*d
                    else:
                        f=target-G
                        # Every nonempty tail sum has reduced denominator > 1.
                        # In the expansion of f, the first two terms can be dropped
                        # when bounding the partial quotient after such a convergent.
                        C=CF(1/f-(1//f))
                        t=3**(j-1)
                        if a*U<=d*d*C*(4*C)**((t-1)//2)*((j+1)//f)**t:
                            raise AssertionError(('unresolved',A,j,h,f,C))
                    counts['leaves']+=1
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


for p,q,rmax in cases[2:]:
    if rmax is None:
        assert (p,q) in [(3,11),(3,13)]
        rmax=RMAX
    assert rmax < ps[-1]
    for r in ps:
        if q<r<rmax:
            solve([2,p,q,r])
print(all_counts)
print("All checks passed.")
