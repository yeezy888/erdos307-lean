"""Exact one-sided sums for the two levels in the switched sieve.
No displayed decimal is used for a comparison. All assertions use integers
or fractions. Run without -O. Based on the functions in chen_constants.py.
"""
from fractions import Fraction as Q
from chen_constants import log_bounds, ceil

assert __debug__
UNIT=10**13
alpha=Q(9,100)
beta=Q(1,3)


def integrals(df,ds,M=30000,n=60000,nj=12000):
    # f,F denote s/(2 exp(gamma)) times the original sieve functions.
    # On [1,infty), f(s)=int_{1}^{s-1} F(v)/v dv for s>=2, f=0 for s<=2.
    # F(s)=1+int_{1}^{s-1} f(v)/v dv for s>=2, F=1 for 1<=s<=2.
    assert df-beta>alpha and 2*alpha<df
    size=ceil(df*M/alpha)+1
    fl,fu=[0]*size,[0]*size
    Fl,Fu=[UNIT]*size,[UNIT]*size
    for i in range(2*M+1,size):
        # Interval [(j-1)/M,j/M]. Both numerators are nondecreasing.
        j=i-M
        fl[i]=fl[i-1]+Fl[j-1]//j
        fu[i]=fu[i-1]+(Fu[j]+j-2)//(j-1)
        Fl[i]=Fl[i-1]+fl[j-1]//j
        Fu[i]=Fu[i-1]+(fu[j]+j-2)//(j-1)
    first=2*Q(fl[int(df*M/alpha)],UNIT)/df
    assert all((n*a).denominator==1 for a in (alpha,beta,df))
    d,apart=int(n*df),int(n*alpha)
    acc=0
    for k in range(apart,int(n*beta)):
        # Upper integrand on [k/n,(k+1)/n] times the width 1/n.
        j=(M*(d-k)+apart-1)//apart
        den=k*(d-k-1)
        assert M<j<size and den>0
        acc+=(Fu[j]*n+den-1)//den
    mid=Q(acc,UNIT)
    # The integrand decreases. Sum left endpoints and round up.
    step=(beta-alpha)/nj
    top=0
    for j in range(nj):
        t=alpha+j*step
        top+=ceil(UNIT*log_bounds(2-3*t,12)[1]/(t*(1-t)))
    rev=step*top/UNIT/ds
    return first,mid,rev


def check():
    h=Q(49,100)
    theta=Q(489,1000)
    # Gafni--Tao, (1.9). The elementary envelopes below come from Table 1.
    for lo,hi,v in [(Q(1,2),Q(7,10),Q(30,13)),
                    (Q(7,10),Q(76,100),Q(30,13)),
                    (Q(76,100),Q(78,100),Q(221,100)),
                    (Q(78,100),Q(796,1000),Q(201,100))]:
        assert lo<hi and (1-theta)*v<2
        assert (1-theta)*(1-hi)*v+2*hi-1<Q(81,100)
    assert Q(189,100)<1/(1-theta)
    for z in (Q(3,5),h):
        assert 2-2*z>(2-z)*h and z>(2-z)*(Q(81,100)-h)
    t,u=Q(247,10000),Q(129,10000)
    df,ds=Q(481,1000),Q(4375,10000)
    assert Q(1,80)<(1-h)*t<u<alpha and t+u<alpha
    assert 2*df<1-t-u and t+u+ds<Q(1,2)-t
    assert t<Q(26,1000)<alpha/2 and t+u+Q(26,1000)<Q(1,2)
    assert 2*Q(26,1000)<alpha
    print("PASS exponent windows, seed test and sieve levels")
    first,mid,rev=integrals(df,ds)
    rev*=(1-t-u)
    diff=first-mid-rev
    for name,x in [('first lower', first),('middle upper',mid),
                   ('reverse upper',rev),('difference lower',diff)]:
        print(name,x,f'{float(x):.10f} (rounded)')
    assert diff>Q(1,80)
    print("PASS difference > 1/80")


if __name__=='__main__':
    check()
