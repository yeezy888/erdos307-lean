"""Replay the integer part of the 61-term, 2e9 < largest, F <= 10^125 check."""
from pathlib import Path
from math import prod
from fractions import Fraction
from verify import parse,check,primes
from certificate import row
import sys

assert __debug__
s=primes(650)
base=[prod(s[:i]) for i in range(61)]
low=2000000001
maximum=10**125//base[60]
qmax=10**125//low//base[59]
assert (maximum,qmax)==(4057139702,570)
ys=[p for p in s if p<=qmax]
assert len(ys)<128
bits=16
assert 10**125//low < base[-1]*s[60]//s[bits]
def generate(n,lim,avail,indices):
    if avail<base[n]:return
    if n==0 or n==lim:
        yield list(range(n))+indices
        return
    for i in range(n-1,lim):
        if ys[i]*base[n-1]>avail:break
        yield from generate(n-1,i,avail//ys[i],[i]+indices)


def main():
    decision=0
    count=0
    freq={}
    opt=Fraction(0)
    for i in generate(60,len(ys),10**125//low,[]):
        count+=1
        assert i[:bits+1]==list(range(bits+1)) and len(set(i))==60 and i==sorted(i)
        v=[ys[j] for j in i]
        A=prod(v)
        assert low*A<=10**125
        if sum(A//p for p in v)*low+A<2*low*A:continue
        decision+=1
        freq[A]=10**125//A
        if len(sys.argv)==1:print(10**125//A,*v)
    assert decision==len(freq)
    print('cores',count,'mass pairs',decision,'low',low,'top',maximum,'qmax',qmax,file=sys.stderr)
    if len(sys.argv)==2:
        t=Path(sys.argv[1]).read_text()
        rec=row(t.splitlines()[-1])
        assert t.splitlines()[-1].startswith('DONE ')
        assert int(rec['cores'])==decision and int(rec['start'])==low and int(rec['stop'])==maximum
        from audit_volume import pi_values
        pi=pi_values([low-1,maximum])
        assert int(rec['primes'])==pi[maximum]-pi[low-1]
        r=parse(t);assert len(r)==len(set(r))==int(rec['leaves'])
        for y in r:
            assert y[-1]>=low and y[-1]<=freq[prod(y[:-1])]
            assert check(y) in ('minus_not_square','plus_not_square','roundoff')
        print('PASS integer generation, independent prime counts and end tests',pi,'terminals',len(r))

if __name__=='__main__':main()

