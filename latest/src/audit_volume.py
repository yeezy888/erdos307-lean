"""Audit individual volume runs, plus coverage in cardinality and largest prime.
Depends on the external 61 theorem. Only --lower 617 uses the maximum-prime certificate.
This file does not retroactively certify the correctness of the inner search.
"""
import math, argparse, re
from pathlib import Path
from collections import defaultdict,Counter
from fractions import Fraction
from verify import parse,primes,check
from certificate import row
E=Path(__file__).resolve().parent.parent/'evidence'
assert __debug__
small=primes(4000)
def pi_values(coords):
    # Independent segmented Eratosthenes implementation.
    coords=sorted(set(coords))
    b=primes(math.isqrt(max(coords)))
    prev,total=0,0
    pi={}
    for end in coords:
        while prev<end:
            hi=min(end,prev+4000000)
            seg=bytearray(b'\1')*(hi-prev)
            if prev==0:seg[0]=0
            for p in b:
                if p*p>hi:break
                start=max(p*p,(prev//p+1)*p)
                if start<=hi:seg[start-prev-1::p]=bytes((hi-start)//p+1)
            total+=seg.count(1)
            prev=hi
        pi[end]=total
    return pi
def wc(p):
    # Check the floor algorithm against an exact integer on the small primes used here.
    l=p.bit_length()-1
    z=p<<(60-l)
    for i in range(20):
        z=z*z>>60
        u=int(z>=1<<61)
        z>>=u
        l=l*2+u
    return (-(-10**16//p),l)
def aggregate(a):return tuple(map(sum,zip(*(wc(p) for p in a))))
def root(a,b):return a[0]>=b[0] and a[1]<=b[1]
def subtract(a,b):return a[0]-b[0],a[1]-b[1]
def parsepair(z):return tuple(map(int,z.split(',')))
def nextprime(n):
    while any(n%k==0 for k in range(2,math.isqrt(n)+1)):n+=1
    return n
def verify_one(f,pi):
    lines=f.read_text().splitlines()
    assert lines[0].startswith('BEGIN ') and lines[-1].startswith('DONE ')
    h,d=row(lines[0]),row(lines[-1])
    assert h['target']=='2/1'
    assert all(h[a]==d[a] for a in ['k','H','B','low','top'])
    k,H,low,top,lo,hi=(int(h[a]) for a in ['k','H','low','top','lo','hi'])
    cut=list(map(int,h['B'].split(',')))
    assert lo==pi[low-1] and hi==pi[top] and k-1<=cut[0]<=cut[-1]<=lo
    assert sorted(cut)==cut and cut[-1]<128
    cut= cut+[cut[-1]]*k
    need=2*10**16,H*3483295
    levels,joins={},defaultdict(list)
    for l in lines[1:-1]:
        if l.startswith('LEAF '):continue
        t=row(l)
        r=int(t['r'])
        if l.startswith('STEP '):
            assert r not in levels
            levels[r]=t
        else:
            assert l.startswith('JOIN ')
            joins[r].append(t)
    possible=set()
    for r in range(1,k):
        a=k-r
        b=cut[r-1]
        ub=cut[r]
        if hi-b<r or hi==lo:continue
        x=small[:a]
        y=small[b:b+r-1]+[max(nextprime(low),small[b+r-1])]
        optL,optR=aggregate(x),aggregate(y)
        L,R=subtract(need,optR),subtract(need,optL)
        if not root(optL,L):continue
        possible.add(r)
        assert r in levels and r in joins,(f,r)
        if 'lb' in levels[r]:
            assert int(levels[r]['lb'])==ub and int(levels[r]['rb'])==b
        else:
            assert b==ub
        j=joins[r]
        assert all(0<=int(t['key'])<b and int(t['records'])<int(h['cap']) for t in j)
        assert sum(int(t['expanded']) for t in j)==int(levels[r]['rows'])
        if len(j)==1:
            t=j[0]
            assert parsepair(t['L'])==L and parsepair(t['R'])==R
        else:
            assert len(j)==2
            u,v=j
            assert u['stored']=='L' and v['stored']=='R'
            assert parsepair(u['R'])==R and parsepair(v['L'])==L
            l1,r2=parsepair(u['L']),parsepair(v['R'])
            via_mass=l1[1]==L[1] and r2[1]==R[1] and l1[0]+r2[0]==need[0]+1
            via_product=l1[0]==L[0] and r2[0]==R[0] and l1[1]+r2[1]==need[1]-1
            assert via_mass or via_product
    assert possible==set(levels)==set(joins) and len(levels)==int(d['levels'])
    for a in ['comparisons','tested','leaves']:
        assert int(d[a])==sum(int(t[a]) for t in levels.values())
    ls=parse('\n'.join(lines))
    assert len(ls)==len(set(ls))==int(d['leaves'])
    for s in ls:
        assert len(s)==k and low<=max(s)<=top
        assert root(aggregate(s),need)
        status=check(s)
        if math.prod(s)<=10**H:assert status in ['minus_not_square','plus_not_square','roundoff']
    return Counter(files=1,rounds=sum(map(len,joins.values())),levels=len(levels),comparisons=int(d['comparisons']),tested=int(d['tested']),leaves=len(ls))
def audit(H,lower,patterns):
    assert (10**(1<<20)).bit_length()==3483295
    fs=sorted(set(f for pat in patterns for f in E.glob(pat)))
    assert fs
    groups=defaultdict(list)
    coords=[]
    for f in fs:
        h=row(f.read_text().splitlines()[0])
        k,h0,lo,hi=(int(h[t]) for t in ('k','H','low','top'))
        assert h0>=H
        coords.extend([lo-1,hi])
        groups[k].append((lo,hi,f))
    pi=pi_values(coords)
    total=Counter()
    for k in sorted(groups):
        assert sum(Fraction(1,p) for p in small[1:k+1])<2
        cursor=lower
        if lower==0:
            first=small[:k]
            cursor=first[-1]+1
            f=math.prod(first)
            v=sum(f//p for p in first)-2*f
            assert v<0 or math.isqrt(v)**2!=v
            print("First k primes separately excluded",k,first[-1])
        start=cursor
        counts=Counter()
        for lo,top,f in sorted(groups[k]):
            assert lo==cursor<=top,(f,cursor,lo)
            cursor=top+1
            counts+=verify_one(f,pi)
        cap=10**H//math.prod(small[:k-1])
        assert cursor>cap
        print('PASS k',k,'range',start,cursor-1,'required through',cap,dict(counts))
        total+=counts
    end=max(groups)
    assert set(groups)==set(range(61,end+1))
    barrier=max(lower,small[end])
    assert math.prod(small[:end])*barrier>10**H
    print('k >=',end+1,'forces max <=',10**H//math.prod(small[:end]),'<',barrier)
    if end==63:
        # x = sqrt(F)/min(A,B) >= 1,  x^2+x^(-2)=s(F)<=T_63 if k<=63.
        t=sum(Fraction(1,p) for p in small[:63])
        c=Fraction(938,1000)
        assert t<c**2+1/c**2
        # k>=64: P_k/T_k is increasing
        assert math.prod(small[:64])/(t+Fraction(1,small[63]))>c**2*10**H
        print('RATIONAL CHECK PASS min(A,B)^2 > (938/1000)^2 * 10^',H)
    print('AUDIT PASS H',H,dict(total))
    return total
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('H',type=int)
    p.add_argument('patterns',nargs='*')
    p.add_argument('--lower',type=int,default=617)
    arg=p.parse_args()
    audit(arg.H,arg.lower,arg.patterns or [f'z{arg.H}*_*_*.log'])
