"""Check the cutoffs and fixed-point constants of the two 206-term searches."""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
from sys import argv
if not __debug__:raise RuntimeError('assertions required')
ps=[n for n in range(7,10001) if all(n%i for i in range(2,isqrt(n)+1))]
def S(n):return sum(Q(1,p) for p in ps[:n])
def fl(r):return r.numerator//r.denominator
alpha=S(205)-Q(6,5)
eps=Q(1,10**23)
assert ps[204:206]==[1283,1289] and alpha>0
for L,cut,bound in [(2**73,10000,2000),(10**22,8000,1900)]:
    assert S(204)+Q(1,cut)+Q(1,bound)<Q(6,5)-eps
    assert 0<L*eps<1
    a=fl(L*alpha)
    b=L//1289
    K=fl(L*(alpha+Q(1,1289)))
    if cut==10000:
        assert (a,K)==(944858956242890488,8272037362557312852)
        assert K+1 < 2**64 and 412<4096
        dele=[(L*(1289-p))//(1289*p) for p in reversed(ps[:205])]
        add=[(L*(p-1289))//(1289*p) for p in ps[205:] if p<=cut]
    else:
        assert a==1000408333057546913 and b==7757951900698215671
        assert a+b+210<2**64
        dele=[L//p-b for p in reversed(ps[:205])]
        add=[b-L//p for p in ps[205:] if p<=cut]
    assert dele==sorted(dele) and add==sorted(add) and add[0]==0
    possible=[h for h in range(206) if sum(dele[:h])+sum(add[:h+1]) <= (K+1 if cut==10000 else a+b+h+3)]
    unbounded=[h for h in range(206) if sum(dele[:h])+sum(add[:h]) <= a+L//cut+2+(h if cut==8000 else 0)]
    assert max(possible)==13 and max(unbounded)==7
    assert 2*max(possible)+3<64
    print('L =',L,'cut =',cut,'next <=',bound,'max h =',max(possible),max(unbounded))
if '--logs' in argv:
    base=Path(__file__).resolve().parents[1]/'build'
    for name,strings in [('gap',['large t pairs=937097 possible=0','bounded t H=145250649 X=7369147855 possible=0']),
                         ('independent',['unbounded last term: pairs=2410109 survivors=0','bounded last term: left=399792142 right=5679540448 survivors=0'])]:
        rows=(base/(name+'.log')).read_text().splitlines()
        assert strings[0] in rows and strings[1]==rows[-1]
        print(name,'summary matches saved figures')
