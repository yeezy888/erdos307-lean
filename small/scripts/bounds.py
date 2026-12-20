# Bounds used to make the 59-prime search finite.
# T = first 59 primes, delta = h(T) - 2.  f(m) = min over |D|=|A|=m of
# sum_D 1/d - sum_A 1/a, attained at D = m largest primes of T, A = first m primes > 277.
from fractions import Fraction as F
def primes_upto(b):
    s=bytearray([1])*(b+1); s[0:2]=b'\x00\x00'
    for i in range(2,int(b**.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(b+1) if s[i]]
PR=primes_upto(2000); T=PR[:59]; after=[p for p in PR if p>277]
delta=sum(F(1,p) for p in T)-2
print("sum of 1/p over first 58 primes =",float(sum(F(1,p) for p in PR[:58])))
print("sum of 1/p over first 59 primes =",float(sum(F(1,p) for p in T)),"; delta =",float(delta))
top=sorted(T,reverse=True)
for m in range(1,8):
    f=sum(F(1,d) for d in top[:m])-sum(F(1,a) for a in after[:m])
    print("m=%d f(m)=%.7f %s"%(m,float(f),"< delta" if f<delta else ">= delta"))
c=F(1,277)-delta
print("added primes satisfy a < 1/(1/277-delta) =",float(1/c),
      "; largest prime below that:",max(p for p in PR if p<1/c))
