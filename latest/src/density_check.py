"""Finite checks for the squarefree-neighbour note. Only the product displays use floats."""
from math import gcd, isqrt, log, log1p, pi, sqrt, fsum, exp, cos
import cmath
from fractions import Fraction as Q
from array import array

assert __debug__


def primes_upto(x):
    flags=bytearray(b'\1')*(x+1)
    flags[0:2]=b'\0\0'
    for j in range(2,isqrt(x)+1):
        if flags[j]:
            flags[j*j::j]=b'\0'*((x-j*j)//j+1)
    return (j for j in range(2,x+1) if flags[j])


def products(x):
    # Extract zeta(2)^(-2) and the phase log(3 L(1,chi_3)/2).
    c=(6/pi**2)**2
    t=sqrt(3)/2
    factors=[]
    terms=[]
    for p in primes_upto(x):
        factors.append(log1p((p-1)/(p*p-1)**2))
        if p>3:
            chi=1 if p%3==1 else -1
            z=complex(.5,t*chi)
            terms.append(.5*log1p(-1/p)+cmath.log(1+p*z/(p*p-1))
                         +1j*t*log1p(-chi/p))
    c*=exp(fsum(factors))
    a=-.5*log(3)+fsum(x.real for x in terms)
    b=t*log(pi/(2*sqrt(3)))+fsum(x.imag for x in terms)
    k=(9/pi**2)*exp(a)*cos(b)/(18*sqrt(pi))
    print(f'cut={x} c={c:.11f} kappa={k:.10f} arg_G={b:.9f} (estimates)')
    return c,k


def mu_naive(n):
    a=1
    for p in range(2,isqrt(n)+1):
        if n%p: continue
        n//=p
        if n%p==0: return 0
        a=-a
    return a if n==1 else -a


def divisors(t):
    return [d for d in range(1,t+1) if t%d==0]


def check(nmax):
    # An ordinary prime-factor sieve independently supplies s(n)*n and the direct answer.
    deriv=array('I',[0])*(nmax+1)
    sf=bytearray(b'\1')*(4*nmax+1)
    for p in primes_upto(nmax):
        if p*p<len(sf):
            sf[p*p::p*p]=b'\0'*((len(sf)-1-p*p)//(p*p)+1)
        for i in range(p,nmax+1,p):
            deriv[i]+=i//p
    assert max(deriv)<len(sf)
    count=0
    for n in range(2,nmax+1):
        if sf[n] and sf[deriv[n]]: count+=1
        if n in (100,1000,10000,100000,1000000,nmax):
            print('direct',n,count)
    test=min(10000,nmax)
    root=isqrt(max(deriv[:test+1]))
    data=[(i,deriv[i]) for i in range(2,test+1) if sf[i]]
    for i,t in data:
        assert gcd(i,t)==1 and abs(mu_naive(t))==sf[t]
    seen=Q(0)
    by6=Q(0)
    grouped=Q(0)
    # For each d, compute the exact Fourier sum via c_h(t)=sum_(a|gcd(h,t)) a mu(h/a).
    for d in range(1,root+1):
        md=mu_naive(d)
        if not md: continue
        b=d*d
        hist=[0]*b
        tot=0
        for i,t in data:
            if gcd(i,d)!=1:continue
            hist[t%b]+=1
            if d%6==0:tot+= (2,1,-1,-2,-1,1)[t%6]
        grouped+=Q(md*tot,b)
        coeff={j:sum(hist[::j]) for j in divisors(b)}
        subtotal=0
        for h in divisors(b):
            r=sum(a*mu_naive(h//a)*coeff[a] for a in divisors(h))
            subtotal+=r
            if h==6:by6+=Q(md*r,b)
        assert subtotal==b*hist[0]
        seen+=Q(md*subtotal,b)
    assert seen==sum(sf[t] for i,t in data)
    assert by6==grouped>0
    print('Mobius and Ramanujan',test,seen,'frequency 6',float(by6))
    for cut in (2,3,5,12,19,50):
        for i,t in data:
            residual=abs(sum(mu_naive(d) for d in range(1,cut+1) if t%(d*d)==0)-sf[t])
            if not residual: continue
            sq=[p for p in range(2,isqrt(t)+1) if t%(p*p)==0]
            assert sq
            if min(sq)>cut:assert residual==1
            else:assert residual<=sum(cut<a<=cut*cut for a in sq)
    print('PASS enumeration, frequency split, pairing at six cutoffs')


if __name__=='__main__':
    for x in (10000,100000,1000000):
        products(x)
    check(1000000)

