"""Read the committed A,B values independently of the generator.
Enumerate 59-sets by omitted primes and check the actual quadratic residuals.
The formal coverage proof in Tests.lean is independent of this diagnostic.
"""
from math import prod
from pathlib import Path
from fractions import Fraction
import sys,re
if not __debug__:raise RuntimeError('assertions required')
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'level61'))
from alt_bounds import P,supports
z=prod(P)
weight={p:z//p for p in P}
k=5*10**54
l=6*10**58
def pairs():
    text=(root/'cf61'/'Tests.lean').read_text()
    blocks=re.findall(r'^  leaf 0x([0-9a-f]+) ',text,re.M)
    assert len(blocks)==395
    for line in blocks:
        u=int(line,16)
        while u:
            u,bits=divmod(u,2**384)
            b,a=divmod(bits,2**192)
            yield a,b
data=list(pairs())
sets=supports()
assert len(data)==len(sets)==49961
maxfrac=Fraction(0)
maxcost=Fraction(0)
sides=[0,0,0]
for w,(a,b) in zip(sets,data):
    m=sum(weight[p] for p in w)
    assert 2*z<=m and 0<a<b and (z*b)%a and (z*a)%b
    delta=z*(a*a+b*b)-m*a*b
    sides[1+(delta>0)-(delta<0)]+=1
    maxfrac=max(maxfrac,Fraction(k*abs(delta),z*(b-a)))
    maxcost=max(maxcost,Fraction(b*b,l*(b-a)))
assert maxfrac<=1 and maxcost<=1
print('49961/49961 certificates passed the independent omission-based reconstruction')
print('error negative, zero, positive:',*sides)
print('maximal error/budget and denominator/budget (decimal display only)',float(maxfrac),float(maxcost))
