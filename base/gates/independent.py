"""Integer and rational checks independent of the Lean proofs. Python >= 3.10."""
from array import array
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import isqrt, gcd, prod
from functools import lru_cache

X=10**6
L=X.bit_length()+1
pr=bytearray([1])*(X+1)
pr[0]=pr[1]=0
free=bytearray([1])*(X+1)
free[0]=0
D=array('Q',[0])*(X+1)
for p in range(2,X+1):
    if not pr[p]:continue
    pr[2*p:X+1:p]=bytes(X//p-1)
    free[p*p:X+1:p*p]=bytes(X//(p*p))
    for m in range(p,X+1,p): D[m]+=m//p

@lru_cache(None)
def divisors(n):
    return [a for a in range(1,n+1) if n%a==0]

def slope(n):
    return Fraction(D[n],n)

def direct(n):
    return sum(n//q for q in divisors(n) if pr[q])

tests=Counter()
def check(g,a,b,u,v,i,j):
    assert gcd(g,a*b)==gcd(a,b)==1
    assert g*D[a]==u*b+i*a and g*D[b]==v*a+j*b
    assert u>0 and v>0
    assert (g*slope(a)-i)*(g*slope(b)-j)==u*v
    for d in divisors(b):
        m=d*d
        assert gcd(D[d],d)==1
        target=d*pow(D[d],-1,m)
        assert (g*g*D[a]*pow(a,-1,m)-g*i-u*v*target)%m==0
        tests['centers']+=1
        if d>1 and (u*v)%d==0:tests['nonunit_multiplier']+=1
    tests['frames']+=1

def encode(n,y,z):
    assert y>z>=0 and y*y<=2*L*n
    assert (y*y-D[n])%n==(z*z-D[n])%n==0
    h=2 if n%2==0 else 1
    g=4//(h*h)
    assert (y+z)%h==(y-z)%h==0
    U,V=(y+z)//h,(y-z)//h
    assert (U*V)%n==0 and (U+V)**2==g*y*y
    a=gcd(n,U); b=n//a
    r=U//a;s=V//b
    assert r*a==U and s*b==V and gcd(a,b)==1
    assert r*s<=2*L and max(a,b)**2<=8*L*n
    u,v=s*s,r*r
    i=(g*D[a]-u*b)//a
    j=(g*D[b]-v*a)//b
    assert max(abs(i),abs(j))<=8*L
    assert max(g*(g*slope(a)-i),g*(g*slope(b)-j))<=32*L
    for w in [n,a,b]:assert D[w]==direct(w)
    check(g,a,b,u,v,i,j);check(g,b,a,v,u,j,i)
    tests['g='+str(g)]+=1
    if not z:tests['zero root']+=1
    if min(a,b)>1:tests['both sides nonempty']+=1
    return a,b,r,s,i,j

def square(n):return n>=0 and isqrt(n)**2==n
# Neither counting pass assumes an actual solution of problem 307.
twin={};root={};signed=[]
for n in range(1,X+1):
    if not free[n]: continue
    d=D[n]
    assert gcd(d,n)==1 and d<=L*n
    if square(d-2*n) and square(d+2*n): signed.append(n)
    vals=[(isqrt(w),c) for c in range(-(d//n),2*L-d//n+1)
          if (w:=d+c*n)<=2*L*n and square(w)]
    small=[(y,c) for y,c in vals if c<=L]
    if len(small)>=2:twin[n]=small
    if len(vals)>=2:
        root[n]=vals
        for (z,_),(y,_) in combinations(vals,2):encode(n,y,z)
    if n<=9000:
        assert [y for y,c in vals]==[y for y in range(isqrt(2*L*n)+1) if (y*y-d)%n==0]
        tests['direct root scan']+=1
assert twin.keys()<=root.keys() and all(n in twin for n in signed)
print('X',X,'L',L,'squarefree',sum(free),'shifts up to L',len(twin),'short roots',len(root),'both signs',len(signed))
print('First and last shifted examples (root,shift)',[(n,twin[n]) for n in sorted(twin)[:4]+sorted(twin)[-3:]])
print('Root and line tests',dict(tests))
assert min(tests['g=1'],tests['g=4'],tests['zero root'],tests['both sides nonempty'])>0

# Non-vacuous artificial data for general affine relations and the gap.
tests.clear()
for a,b,g in product(range(1,61),range(1,61),range(1,6)):
    if not free[a*b] or gcd(a*b,g)>1: continue
    u=g*D[a]*pow(b,-1,a)%a or a
    v=g*D[b]*pow(a,-1,b)%b or b
    i=(g*D[a]-u*b)//a
    j=(g*D[b]-v*a)//b
    check(g,a,b,u,v,i,j)
    if a==1 or b==1:continue
    A,B=g*slope(a)-i,g*slope(b)-j
    for c,e in product(divisors(a),divisors(b)):
        if e==b:continue
        q=g*slope(a//c);s=g*slope(b//e)
        h=c*e
        assert A*B==u*v and A*B*h>=1
        delta=h*(A*B-(A-q)*(B-s))
        assert delta.denominator==1
        assert 2*h*q*B>=1 or 2*h*s*A>=1
        tests['integral gaps']+=1
print('Additional affine tests',dict(tests))
assert tests['integral gaps']>0 and tests['nonunit_multiplier']>0
print('All exact tests passed.')

