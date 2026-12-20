"""Coverage and end tests for H=126. Requires the k>=61, max>=617, and k=61 max>2e9 results.
Rebuild evidence/segments126.log by feeding the intervals from 'ranges' to
check_large61.cpp. The primary sieve is different from this independent count.
"""
from math import prod
from fractions import Fraction
from collections import Counter,defaultdict
import sys
from audit_frontier import E,nums,row,frontier,sieve,small,parse,check,wc
assert __debug__
def ranges():
    for lo,hi in ((2000000001,17600000000),(17600000001,40571397028)):
        for u in range(lo,hi+1,600000000):yield (u,min(u+599999999,hi))
def refs():
    data={}
    s=(E/'segments126.log').read_text().splitlines()
    assert len(s)==len(list(ranges()))
    assert 10**126//prod(small[:60])==40571397028
    assert 10**126//prod(small[:59])//2000000001==5700
    assert sum(wc(p)[0] for p in small[:61])-wc(small[26])[0]+wc(2000000001)[0]<2*10**16
    for (lo,hi),line in zip(ranges(),s):
        l,u,w,c,num,cores=map(int,line.split())
        assert (l,u)==(lo,hi)
        p,q=wc(lo)
        assert (w,c)==(2*10**16-p,126*3483295-q)
        assert num>0 and cores>0
        data[lo]=(hi,w,c,num,cores)
    return data

def large(f,reference):
    lines=f.read_text().splitlines()
    assert lines[0].startswith('BEGIN ') and lines[-1].startswith('DONE ')
    h,d=map(row,[lines[0],lines[-1]])
    assert h['mode']=='run' and nums(h,'k','H','step','q','bits')==(61,126,600000000,5700,26)
    assert nums(h,'k','H','low','top')==nums(d,'k','H','low','top')
    lo,hi=nums(h,'low','top')
    total=Counter(files=1)
    cols=['primes','cores','comparisons','hits','leaves']
    allsets=[]
    queue=[]
    for text in lines[1:-1]:
        if text.startswith('LEAF '):
            queue+=parse(text+'\n')
            continue
        assert text.startswith('SEG ')
        a=row(text)
        assert int(a['low'])==lo
        assert nums(a,'top','w','c','primes','cores')==reference[lo]
        r=int(a['top'])
        assert r==min(lo+599999999,hi)
        assert len(queue)==int(a['leaves'])<=int(a['hits'])<=int(a['comparisons'])
        for y in queue:
            assert len(y)==61 and y[-2]<=5700 and lo<=y[-1]<=r
            if prod(y)<=10**126:
                assert check(y) in ('minus_not_square','plus_not_square','roundoff')
        allsets+=queue
        queue=[]
        total.update(segments=1)
        total.update({e:int(a[e]) for e in cols})
        lo=r+1
    assert not queue and lo==hi+1
    assert all(int(d[e])==total[e] for e in cols+['segments'])
    assert len(allsets)==len(set(allsets))
    return total

def main(partial):
    reference=refs()
    files=sorted(E.glob('v126a_*.log'))
    groups=defaultdict(list)
    counts=defaultdict(Counter)
    ps=None
    for f in files:
        h=row(f.read_text().splitlines()[0])
        k,H,lo,hi=nums(h,'k','H','low','top')
        assert 61<=k<=64 and H==126
        if k==61:res=large(f,reference)
        else:
            if ps is None:ps=sieve(143361826)
            res=frontier(f,ps)
        groups[k].append((lo,hi))
        counts[k]+=res
        print('PASS',f.name,dict(res))
    if partial:
        print('PARTIAL ONLY')
        return
    for k in range(61,65):
        cursor=start=617 if k!=61 else 2000000001
        for low,top in sorted(groups[k]):
            assert low==cursor<=top,(k,cursor,low,top)
            cursor=top+1
        assert cursor>10**126//prod(small[:k-1])
        print('PASS',k,start,cursor-1,dict(counts[k]))
    assert small[small.index(613)+1]==617 and (10**(1<<20)).bit_length()==3483295
    assert sum(Fraction(1,p) for p in small[1:65])<2
    assert prod(small[:65])>10**126
    # Use the largest-prime floor in the upper bound on reciprocal mass.
    t=sum(Fraction(1,p) for p in small[:63])+Fraction(1,617)
    c=Fraction(935,1000)
    assert t<c**2+1/c**2
    assert prod(small[:65])/sum(Fraction(1,p) for p in small[:65])>c**2*10**126
    print('PASS min(A,B)>9.35 * 10^62')
    print('PASS H=126, applying the two stated largest-prime lower bounds.')
    print('k >= 62 totals',dict(sum((counts[k] for k in (62,63,64)),Counter())))

if __name__=='__main__':
    if '--ranges' in sys.argv:
        for a,b in ranges():print(a,b)
    else:main('--partial' in sys.argv)
