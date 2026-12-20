"""Produce the four CRT candidates from a semiprime and test the other square."""
from math import prod,isqrt
from factors import vals,P

def tonelli(n,p):
    assert p%2 and pow(n,(p-1)//2,p)==1
    s,d=0,p-1
    while not d%2: s+=1; d//=2
    z=next(a for a in range(2,1000) if pow(a,(p-1)//2,p)==p-1)
    c=pow(z,d,p)
    x,t=pow(n,(d+1)//2,p),pow(n,d,p)
    while t!=1:
        i=next(j for j in range(1,s) if pow(t,2**j,p)==1)
        b=pow(c,2**(s-1-i),p)
        s,c,t,x=i,b*b%p,t*b*b%p,x*b%p
    assert x*x%p==n%p
    return x

def roots(y, factors, neg=False):
    d,a,b=vals(y)
    M = b if neg else a
    assert prod(factors)==M
    out=[0];m=1
    for p in factors:
        s=tonelli(d,p)
        out=[r+m*((w-r)*pow(m,-1,p)%p) for r in out for w in [s,p-s]]
        m*=p
    for r in out: assert r*r % M==d%M
    return sorted(out)

def report(y,factors):
    d,a,b=vals(y)
    for s in roots(y,factors):
        q=(s*s-d)//a
        u=b*q+d
        div=next((p for p in P(5000) if q%p==0),None)
        bad=next((p for p in P(500) if pow(u,(p-1)//2,p)==p-1 and p!=2),None)
        print('s =',s,'\nq =',q,'\nfactor',div,'non-square mod',bad,'is square?',isqrt(u)**2==u)

fac1471=[557832992550058754500480128709,945952647286843287573421034499336808981479922028581221110433720552499280059844036597393]
if __name__=='__main__': report(1471,fac1471)

