"""Exact arithmetic for the joint short-interval and marked-prime construction.
Relies on the same outward-rounded linear sieve integrals as chen80.py.
"""
from fractions import Fraction as F
from chen80 import alpha,integrals
assert __debug__

def case(T,L,DF,DS,J,den,bound):
    t,l,df,ds,j0=(F(x,100000) for x in (T,L,DF,DS,J))
    y=F(59,100)*t*F(606,1606)
    delta=F(141,100)*t*F(606,1606)
    tau=1+l-t
    assert F(59,100)>F(7,12)
    assert delta>(1+l)/den
    assert l==0 or (1+l)/den<delta<l
    assert delta<alpha and (1+l)/12<alpha
    assert 0<y<t and t+l<alpha and 2*l<alpha
    assert F(3,4)+2*l<tau and F(1,2)+2*l<tau
    assert max(2*t,t+l+F(1,4))<F(3,4)
    # Forward sieve. The large-conductor estimate uses 13/14+1/100.
    assert 3*l+df<tau/2
    assert (F(13,14)+F(1,100))*tau<tau-l
    assert tau/2+l+df<tau-l
    # Switched sieve.
    assert 0<t-y<j0 and t-y<alpha/2
    assert t+l+ds<F(1,2)-t+y
    assert ds/2>t+l and ds/2<tau
    assert 2*j0<alpha and j0/10<y
    assert F(11,10)*j0-y<alpha/2 and F(21,10)*j0-y<F(1,2)
    assert 1-t+y>0
    a,b,c=integrals(df,ds,M=30000,n=300000,nj=12000)
    c*=tau
    print(f"case {den} y={y} delta={delta} tau={tau}")
    for label,q in [('lower',a),('middle upper',b),('switched upper',c),('difference lower',a-b-c)]:
        print(label,q,f'{float(q):.10f} (rounded)')
    assert a-b-c>bound
    print('PASS all margins, difference >',bound)

if __name__=='__main__':
    case(3770,0,48110,43280,3000,50,F(1,250))
    case(1230,660,47725,47140,1100,155,F(1,100))

