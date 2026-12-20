"""Independent reconstruction of feasible pivots and all frontier cuts.
Also checks interval coverage, console accounting, and exact terminal tests.
The recursive enumeration itself remains part of the trusted computation.
"""
from collections import Counter,defaultdict
from math import prod,isqrt
from fractions import Fraction
from functools import lru_cache
from bisect import bisect_left,bisect_right
from array import array
from audit_volume import E,verify_one,small,pi_values,aggregate,wc
from certificate import row
from verify import check,parse
import sys
assert __debug__

def sieve(y):
    s=bytearray(b'\1')*(y+1)
    s[:2]=b'\0\0'
    for p in range(2,isqrt(y)+1):
        if s[p]:s[p*p::p]=bytes((y-p*p)//p+1)
    return array('I',(i for i,x in enumerate(s) if x))
@lru_cache(None)
def val(p):return wc(p)
def nums(t,*keys):
    return tuple(int(t[a]) for a in keys)
def frontier(f,ps):
    lines=f.read_text().splitlines()
    assert lines[0].startswith('BEGIN ') and lines[-1].startswith('DONE ')
    h=row(lines[0])
    d=row(lines[-1])
    assert all(h[a]==d[a] for a in ('k','H','low','top'))
    k,H,low,top,lo,hi,cap=nums(h,'k','H','low','top','lo','hi','cap')
    assert k in [62,63,64] and H in (125,126) and h['mode']=='run' and h['pick']=='0'
    assert hi==bisect_right(ps,top) and lo==bisect_left(ps,low) and hi>lo>k
    assert lines[1].startswith('SCORE ')
    A,B,T=nums(row(lines[1]),'A','B','T')
    score=lambda w,c:B*c-A*w
    want,limit=2*10**16,H*3483295
    assert 0<=A<=1 and 0<=B<=10**9 and A+B>0 and T==score(want,limit)
    cuts={}
    m=2
    while lines[m].startswith('CUT '):
        i,j,t=nums(row(lines[m]),'i','j','t')
        assert (i,j) not in cuts
        cuts[i,j]=t
        m+=1
    assert lines[m].startswith('PLANNED ')
    m+=1
    # Other positions cannot produce a new transition in this version.
    # At position i = k-2 the flag is always false. At i <= k-21 it is true.
    L,R=defaultdict(list),defaultdict(list)
    cut_count=len(cuts)
    for i in range(k-21,k-1):
        r=k-1-i
        wl,cl=aggregate(ps[:i])
        for j in range(i,hi-r):
            w,c=val(ps[j])
            tail=[*ps[j+1:j+r],ps[max(lo,j+r)]]
            wr=cr=0
            for p in tail:
                x,y=val(p)
                wr+=x;cr+=y
            if wl+w+wr<want or cl+c+cr>limit:break
            mn=score(wl,cl)
            mx=T-score(w,c)-score(wr,cr)
            assert mn<=mx
            t=mx if i==k-21 else mn-1 if i==k-2 else cuts.pop((i,j))
            assert mn-1<=t<=mx
            if t>=mn:L[k-i-1].append(j)
            if t<mx:R[k-i].append(j)
    assert not cuts
    active=sorted(set(L)&set(R),reverse=True)
    count=Counter(files=1,cuts=cut_count)
    for r in active:
        assert lines[m].startswith('RANK ') and lines[m+1].startswith('TABLE '),(f,r,lines[m])
        rank,table=map(row,lines[m:m+2])
        assert nums(rank,'r','L','R','maxL','minR')==(r,len(L[r]),len(R[r]),max(L[r]),min(R[r]))
        assert int(table['r'])==r
        m+=2
        emitted=0
        while lines[m].startswith('LEAF '):
            emitted+=1
            m+=1
        assert lines[m].startswith('LEVEL ')
        level=row(lines[m])
        assert int(level['r'])==r
        m+=1
        cl,cr,key,size=nums(table,'cl','cr','key','max')
        left=table['store']=='L'
        assert left==(cl<cr) and table['store'] in ('L','R')
        assert 0<key<k-r and key<=26 and size==min(cl,cr,cap) and size>0
        stored,expanded,blocks,probes,comparisons,candidates,tested,leaves=nums(level,'stored','expanded','blocks','probes','comparisons','candidates','tested','leaves')
        assert min(cl,cr)==stored and expanded>=stored>=1 and (left or expanded==stored)
        assert blocks==(expanded+size-1)//size and probes%blocks==0
        other=probes//blocks
        assert other==max(cl,cr) or other>=max(cl,cr)==cap+1
        assert emitted==leaves<=tested<=candidates<=comparisons
        count.update(levels=1,rounds=blocks,comparisons=comparisons,tested=tested,leaves=leaves)
    assert m==len(lines)-1
    terminals=parse('\n'.join(lines))
    assert len(terminals)==len(set(terminals))==count['leaves']
    for t in terminals:
        assert len(t)==k and low<=max(t)<=top
        if prod(t)<=10**H:assert check(t) in ('minus_not_square','plus_not_square','roundoff')
    return count


def audit(partial=False):
    # Relies on certificate.py through 613 and audit_pair.py up to 2e9 for k=61.
    # wide61.py must be run separately as stated in the note.
    assert (10**(1<<20)).bit_length()==3483295
    fs=list(E.glob("fra_*.log"))+[E/"z125a_63_2048.log",E/"z125a_63_4096.log"]
    ps=sieve(14336182)
    fs=sorted(fs)
    xs=defaultdict(list)
    counts=Counter()
    for f in fs:
        h=row(f.read_text().splitlines()[0])
        k,H,low,top=nums(h,'k','H','low','top')
        assert H==125 and k in (62,63)
        result=frontier(f,ps) if 'mode' in h else verify_one(f,pi_values([low-1,top]))
        print('PASS',f.name,dict(result))
        xs[k].append((low,top))
        counts+=result
    if partial:
        print('PARTIAL ONLY')
        return
    assert ps[bisect_right(ps,613)]==617
    for k in (62,63):
        cursor=617
        for low,top in sorted(xs[k]):
            assert low==cursor<=top,(k,cursor,low,top)
            cursor=top+1
        assert cursor>10**125//prod(small[:k-1])
        print('PASS',k,617,cursor-1)
    assert sum(Fraction(1,p) for p in small[1:64])<2
    c=Fraction(938,1000)
    t=sum(Fraction(1,p) for p in small[:63])
    p64=prod(small[:64])
    assert t<c**2+1/c**2 and p64>10**125
    assert p64/(t+Fraction(1,small[63]))>c**2*10**125
    assert c**2*10**125>(2966*10**59)**2
    print('PASS min(A,B) > 2.966 * 10^62')
    print('PASS H=125 for k >= 62 using lower limit 617',dict(counts))

if __name__=='__main__':audit('--partial' in sys.argv)
