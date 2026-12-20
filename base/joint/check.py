#!/usr/bin/env python3
"""Integer and rational checks for the deletion-branch supplement."""
from fractions import Fraction as F
from math import isqrt, factorial, gcd

def step(x, a, b, m):
    c = (x*a+b)%m
    return (a+c)%m, c

def check_period(x, m, period, left, right, pc, qc):
    v = base = ((x+2)%m,(x+1)%m)
    for i in range(period):
        a,b = v
        ok = all(a%p or (p*(x*a+b)-a)%(p*p)==0 for p in left)
        ok &= all(b%p or (p*a-b)%(p*p)==0 for p in right)
        if pc: ok &= (b*b+a*a-a*b)%pc != 0
        if qc: ok &= ((x+1)*a*a+1)%qc != 0
        assert not ok, (x,m,i)
        v=step(x,*step(x,a,b,m),m)
    assert v==base
    print("x congruent to",x,"mod",m,":",period,"residues, all excluded")

def primes(Y):
    return [p for p in range(2,Y+1) if all(p%q for q in range(2,isqrt(p)+1))]

def rank(p):
    a,b = 0,1
    for d in range(1,p*p+1):
        a,b = b,(7*b-a)%p
        if not a:return d
    raise AssertionError

def rank_table():
    # N = 2j+2. The conditions b odd, 4 not dividing a, and the
    # 7-adic lift force N congruent to 40 modulo 42.
    v = base = (7,6)
    m = 4*49
    for j in range(42):
        a,b = v
        if (b&1) and a%4 and (not (a%7==0) or (7*b-a)%49==0):
            assert (2*j+2)%42==40
        v=step(5,*step(5,a,b,m),m)
    assert v==base
    table=[(p,rank(p)) for p in primes(281) if gcd(rank(p),21)>1]
    assert len(table)==30
    assert sum(F(1,p) for p,_ in table)>F(13,10)
    # A zero repeats precisely at multiples of its first index.
    for p,d in table:
        assert all((u%gcd(d,42)) for u in [40,79])
    print("excluded primes and ranks",table)

def analytic():
    # Elementary bounds for the constant B in Rosser and Schoenfeld.
    S=10**15
    floorlog=2*sum(F(9,11)**(2*k+1)/(2*k+1) for k in range(100))
    assert floorlog>F(230258,100000)
    h=F(sum((S+j-1)//j for j in range(1,10001)),S)
    r=F(sum(S//(k*p**k) for p in primes(2000) for k in range(2,21)),S)
    assert h-4*F(230258,100000)-r < F(262,1000)
    def exp_lower(t):
        return sum(t**k/factorial(k) for k in range(60))
    assert exp_lower(F(2303,1000))>10
    assert exp_lower(F(7057,1000))>504*F(2303,1000)
    assert 504*F(230258,100000)>1000
    assert F(7057+262+1,1000)+F(1,10000)-F(13,10)<6+F(1,42)
    print("analytic constants verified using rational arithmetic")

if __name__=="__main__":
    assert __debug__
    check_period(3,2525,10,[5],[],0,101)
    check_period(4,6975,30,[3],[5],31,0)
    check_period(8,28,4,[2],[],7,0)
    rank_table()
    analytic()

