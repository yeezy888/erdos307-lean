"""Check the exhaustive outer ranges and all terminal candidates, not the inner join."""
from fractions import Fraction as F
from itertools import accumulate
from math import prod,comb
from bisect import bisect_right
from verify import parse,check,primes
from certificate import row,witnesses,base
from audit_volume import pi_values
import sys
assert __debug__
cut,top=50000,2*10**9
scale=10**16
def w(p):return -(-scale//p)
ps=primes(cut)
weights=list(map(w,ps))
pref=[0]+list(accumulate(weights))

def direct(n,g):
    # Choose largest prime first, for each cap count all completions in bulk if possible.
    # A valid 59- or 60-core always contains 2 due to the mass constraint.
    def rec(h,r,t):
        if h<r or pref[r]<t:return 0
        if h==r or r==0:return 1
        if pref[h]-pref[h-r]>=t:return comb(h,r)
        j=bisect_right(neg,pref[r-1]-t,0,h)
        if r==1:return j
        out=0
        while j>r:
            if pref[j]-pref[j-r]>=t:
                return out+comb(j,r)
            j-=1
            out+=rec(j,r-1,t-weights[j])
        return out+1
    neg=[-x for x in weights]
    return rec(len(ps),n,g)
def prep():
    # If p_max<=cut, majorisation of 61 reciprocal weights gives product below 10^123.
    mass=sum(F(1,p) for p in ps[:58])
    x=2-mass-F(2,cut)
    assert F(1,cut)<x<F(1,ps[58]) and prod(ps[:58])*cut**2/x<10**123
    assert mass+F(3,cut)<2
    print('no more than 2 >',cut,'; small maximum implies F < 10^123',flush=True)
    out={}
    for j,key in [(2,34),(1,26)]:
        g=2*scale-j*w(cut+1)
        n=61-j
        assert pref[n+1]-weights[key]<g
        out[j]=direct(n,g)
        print('PASS independent enumeration, mode',j,'goal',g,'small cores',out[j],flush=True)
    return out
def run():
    counts=prep()
    if '--counts' in sys.argv:return
    pi=pi_values([cut,top])
    print('independent prime count',pi,flush=True)
    leaves=[]
    for mode,name,keys,pre in [(1,'one61',26,56),(2,'two61',34,12)]:
        lines=(base/(name+'.log')).read_text().splitlines()
        for i,wort in [(0,'BEGIN'),(1,'SIEVE'),(2,'PLAN'),(-1,'DONE')]:
            assert lines[i].startswith(wort+' ')
        h,s,p,d=map(row,[lines[0],lines[1],lines[2],lines[-1]])
        assert h['target']=='2/1'
        assert [int(h[t]) for t in ('mode','k','cut','top','bits','pre','goal')]==[mode,61,cut,top,keys,pre,2*scale-mode*w(cut+1)]
        assert int(s['small'])==pi[cut] and int(s['large'])==pi[top]-pi[cut]
        assert int(p['begin'])==0 and p['end']==p['total']
        if mode==1:assert p['total']==p['tasks'] and d['bases']==d['probes']
        if mode==2:assert int(p['total'])==2**pre and p['tasks']==d['bases']
        assert int(d['bases'])==counts[mode]
        vals=parse('\n'.join(lines))
        assert len(vals)==int(d['hits'])
        for a in vals:
            assert len(a)==61 and a[-1]<=top and sum(t>cut for t in a)==mode
            assert check(a)=='minus_not_square'
        leaves+=vals
        print('PASS',name,d,flush=True)
    assert len(leaves)==len(set(leaves))
    witnesses(leaves,top,'--write' in sys.argv)
    print('PASS external bounded support search audit, k=61, p_max<=',top,len(leaves),'terminal supports')
if __name__=='__main__':run()
