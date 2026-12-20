"""Independent exact tests for the arithmetic, not an input to the proof."""
from collections import Counter
from math import gcd, isqrt, prod
from fractions import Fraction
from itertools import product
from random import Random

def factor(n):
    assert n>=1
    out=[]
    p=2
    while p*p<=n:
        if n%p==0:
            if n%(p*p)==0: return None
            n//=p
            out.append(p)
        p+=1
    if n>1: out.append(n)
    return tuple(out)
Y=1600
parts={n:t for n in range(1,Y+1) if (t:=factor(n)) is not None}
u=list(parts)
frac={n:sum((Fraction(1,p) for p in t), Fraction(0)) for n,t in parts.items()}
assert len(set(frac.values()))==len(u)
assert all(x.denominator==i for i,x in frac.items())
a={i:f.numerator for i,f in frac.items()}
def det(i,j): return a[i]*j-a[j]*i
def rad_divisors(n):
    result=[1]
    for p in parts[n]:
        result += [d*p for d in result]
    return result
def c(d): return d*pow(a[d],-1,d*d)%(d*d)

prescribed=prescribed_nonunit=0
for n in u:
    for d in rad_divisors(n):
        assert a[d]*n%(d*d)==d*a[n]%(d*d)
        assert gcd(a[n],d)==1
        assert n*pow(a[n],-1,d*d)%(d*d)==c(d)
        for p in parts[d]: assert c(d)%(p*p)==p
        prescribed+=1
        prescribed_nonunit+=d>1
print("distinct reduced fractions",len(u),"prescribed residues",prescribed,"nontrivial moduli",prescribed_nonunit)

def leg(t,p):
    v=pow(t%p,(p-1)//2,p)
    return -1 if v==p-1 else v
P=[p for p in range(3,69) if parts.get(p)==(p,)]
checks=0
for p in P:
    for i in range(p):
        for j in range(p):
            assert sum(leg(t-i,p)*leg(t-j,p) for t in range(p))==p*(i==j)-1
            checks+=1
print("Legendre correlations",checks)
mset=[1,-1,2,-6,17]
A=u[:107]
tests={}
lab={}
for p in P:
    lab[p]={x:(a[x]*pow(x,-1,p)%p if x%p else 0) for x in A}
    base=[leg(det(x,y),p) if (x*y)%p else 0 for x in A for y in A]
    for m in mset: tests[p,m]=[v*leg(m,p) for v in base]

obs=sum((x!=y and det(x,y)==0) for x in A for y in A)
assert not obs
detected=correlation=0
for p,q in product(P,repeat=2):
    energy=sum(v*v for v in Counter((lab[p][x],lab[q][x]) for x in A).values())
    for m in mset:
        b=sum(x*y for x,y in zip(tests[p,m],tests[q,m]))
        assert b*b<=p*q*energy**2
        correlation+=1
for k,(x,y) in enumerate(product(A,repeat=2)):
    z=det(x,y)
    if not z: continue
    for m in mset:
        if z%m or z//m<=0 or isqrt(z//m)**2!=z//m: continue
        for p in P: assert tests[p,m][k]==int((x*y*z)%p!=0)
        detected+=1
print("two-prime estimates",correlation,"fixed-quotient detections",detected)

offs=0
groups=0
for w in [1,2,4,8,16,32,64,128,256]:
    hist=Counter()
    fast=0
    aa=u[:220]
    for d in range(w,2*w):
        terms=[a[i]*pow(i,-1,d*d)%(d*d) for i in aa if gcd(i,d)==1]
        fast+=sum(cn*(cn-1) for cn in Counter(terms).values())
    direct=0
    for x,y in product(aa,repeat=2):
        if x==y: continue
        z=det(x,y)
        for d in range(w,2*w):
            if z%(d*d): continue
            m=z//(d*d)
            assert m!=0 and abs(m)<=aa[-1]**2*aa[-1].bit_length()//(w*w)
            assert m*z==(m*d)**2
            hist[m]+=1
            direct+=gcd(x*y,d)==1
    assert direct==fast
    offs+=sum(hist.values())
    groups+=len(hist)
print("off-diagonal events (denominator restriction relaxed)",offs,"signed quotient groups",groups)

rng=Random(307)
cnt=0
nonzero=0
for _ in range(800):
    U=rng.randrange(40,1000); V=rng.randrange(40,1000)
    AA=[x for x in u if x<=U]; BB=[x for x in u if x<=V]
    D=rng.randrange(2,100)
    n=eu=ev=0
    for d in range(D,D+5):
        def histogram(seq):
            return Counter(a[i]*pow(i,-1,d*d)%(d*d) for i in seq if gcd(i,d)==1)
        A1=histogram(AA)
        B1=histogram(BB)
        cc=c(d) if d in parts else rng.randrange(d*d)
        n+=sum(v*B1[(cc-t)%(d*d)] for t,v in A1.items())
        eu+=sum(v**2 for v in A1.values())
        ev+=sum(v**2 for v in B1.values())
    assert n*n<=eu*ev
    cnt+=1
    nonzero+=n>0
print("incidence bounds",cnt,"nonzero cases",nonzero)

cnt=0
for T in [2,3,5,7,16,29,123,10**6]:
    J=(16*T**48).bit_length()
    for r in [3,4*J*T**13,16*T**11//J,4*T**12,T**13]:
        for s in [3,min(4*J*T**13,16*T**24//r)]:
            for w in [(T**19+1)//2,T**19,J**2*T**23]:
                def E(t): return w*t**2+2*(J*t**4//w**2)*(1604*J**4*t**3)
                assert E(r)*E(s)<=(2**29*J**5*T**47)**2
                cnt+=1
print("exponent corner checks",cnt)
print("All independent integer checks passed. No existence test used any presumed solution.")

