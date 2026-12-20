"""A diagnostic for the 15+46 split, using only exact integers and fractions.
The example passes coarse bounds, but fails the exact equation.
"""
from fractions import Fraction as R
from math import prod,isqrt
from pathlib import Path
if not __debug__:raise RuntimeError('Run without -O')
P=[n for n in range(2,350) if all(n%p for p in range(2,isqrt(n)+1))]
def S(A):
    return sum((R(1,p) for p in A),R())
assert len(P)>=62 and S(P[1:62])<2
assert S(P[:58])+R(3,2400)<2
assert prod(P[1:47])>15*2400**12*10**42
print('odd side minimum product',prod(P[1:47]))
print('exact bound implies z > 10^21')
F=P[:60]
G=[2,3,23,97]+F[-10:]
Q=[p for p in F if p not in G]
assert len(G)==14 and len(Q)==46 and 2 in G and max(G)<797 and max(Q)<=10**6
assert S(F)>2 and R(925,1000)<S(G)<R(1081,1000) and S(G)*S(Q)<1
d=prod(G); c=int(d*S(G))
assert c==d*S(G) and d>2**93
z=S(Q)/(1-S(G)*S(Q))
assert z<10**21 and z.denominator>1
assert (prod(Q)-d)%c!=0
print('G',G)
print('D(G)',d,'> 2^93')
print('coarse interval and strict mass-product tests passed')
print('exact completion fails: z is not integral and z < 10^21')
print('remainder of (D(Q) - D(G)) modulo N(G)',(prod(Q)-d)%c)

