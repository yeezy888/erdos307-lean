"""Cross-check outer enumeration and terminal witnesses (not a proof of the inner search).
Run with python3 -B src/certificate.py from research19. No external modules.
"""
from bisect import bisect_right, bisect_left
from collections import Counter
from fractions import Fraction
from pathlib import Path
import argparse, csv, math, re
from verify import check, parse, primes

if not __debug__:
    raise SystemExit("Run without -O")
L=10**16
base=Path(__file__).resolve().parent.parent / 'evidence'

def costs(y):
    ps=primes(y)[1:]
    assert sum(Fraction(1,p) for p in ps)<2
    w=[-(-L//p) for p in ps]
    return w,L//2+sum(w)-2*L,ps

def sums(weights,budget,width=0):
    # The key is total omitted weight followed by the omission mask.
    a=[0]
    for i,w in enumerate(weights):
        b=(w<<width)+(1<<i if width else 0)
        a.extend([t+b for t in a if (t>>width)<=budget-w])
    a.sort()
    return a

def count(weights,c):
    j=len(weights)//2
    u,v=sums(weights[:j],c),sums(weights[j:],c)
    return sum(bisect_right(v,c-k) for k in u)

def row(s):return dict(z.split('=',1) for z in s.split() if '=' in z)
def record(f,tag,allow_progress=False):
    lines=f.read_text().splitlines()
    labels=[j for j,l in enumerate(lines) if l.startswith(tag+' ')]
    if allow_progress:
        assert labels and not any(l.startswith('DONE ') for l in lines)
    else:
        assert len(labels)==1 and labels[0]==len(lines)-1
    k=labels[-1]
    assert lines[0].startswith('BEGIN ')
    h=row(lines[0])
    if h.get('gpu') is not None:
        [tasks]=[row(l) for l in lines if l.startswith('TASKS ')]
        h.update(tasks)
    d=row(lines[k])
    ls=parse('\n'.join(lines[:k+1]))
    assert len(set(ls))==len(ls)==int(d['leaves'])
    return h,d,ls

def common(h,d,ls,y,b,g,cut,i,total):
    w,c,ps=costs(y)
    assert (int(h['max']),int(h['budget']),int(h['cut']))==(y,c,cut)
    assert int(d['max'])==y and int(d['n'])==len(ps)+1
    assert d['shards']==f'[{i},{i+1})/{total}' and int(d['B'])==b and int(d['G'])==g
    for s in ls:
        assert max(s)<=y and check(s)=='minus_not_square'
    return w,c,ps

def cpu(name,y,b,cut):
    h,d,ls=record(base/(name+'.log'),'DONE')
    w,c,ps=common(h,d,ls,y,b,5,cut,0,1)
    assert h['target']=='2/1'
    n=count(w[:cut],c)
    assert n==int(h['tasks']) and d['roots']==f'{n}/{n}'
    assert count(w[:b],c)==int(d['prefix'])
    print('PASS CPU',y,n,'roots',d['prefix'],'prefixes',len(ls),'leaves')
    return set(ls)

def sorted_run(y,b,cut,partial=False):
    w,c,ps=costs(y)
    roots=sums(w[:cut],c,cut)
    ext=sums(w[cut:b],c)
    n=len(roots)
    assert n==count(w[:cut],c)
    all_leaves=set()
    total_prefixes=0
    for i in (0,1):
        size=len(range(i,n,2))
        jobs=[base/f'v{y}_{i}.log']
        if y==613:
            jobs.extend(sorted(base.glob(f'tail{i}_*_*.log'),key=lambda p:int(p.stem.split('_')[1])))
        cursor=0
        for j,f in enumerate(jobs):
            progress=(y==613 and j==0)
            h,d,ls=record(f,'PROGRESS' if progress else 'DONE',progress)
            common(h,d,ls,y,b,3,cut,i,2)
            assert int(h['all'])==n and int(h['selected'])==size and h['order']=='cost'
            done,assigned=map(int,d['roots'].split('/'))
            if not j:
                assert assigned==size and h['target']=='2/1'
                assert int(h['B'])==b and int(h['G'])==3
            else:
                assert int(h['lo'])==cursor and int(h['hi'])==cursor+done
                assert f.stem==f'tail{i}_{cursor}_{cursor+done}' and done==assigned
            stop=cursor+done
            assert cursor<stop<=size
            # Check the number of B-prefixes below the segment from scratch.
            count_b=sum(bisect_right(ext,c-(roots[2*k+i]>>cut)) for k in range(cursor,stop))
            assert int(d['prefix'])==count_b,(f,d['prefix'],count_b)
            total_prefixes+=count_b
            for s in ls:
                assert s not in all_leaves
                all_leaves.add(s)
                m=sum(1<<k for k,p in enumerate(ps[:cut]) if p not in s)
                cost=sum(w[k] for k in range(cut) if m>>k&1)
                key=(cost<<cut)+m
                z=bisect_left(roots,key)
                assert roots[z]==key and z%2==i and cursor<=z//2<stop
            print('PASS',f.stem,'shard',i,f'[{cursor},{stop})',count_b,'prefixes',len(ls),'leaves')
            cursor=stop
        if not partial:assert cursor==size,(i,cursor,size)
    if not partial:
        assert total_prefixes==count(w[:b],c)
        print('PASS joint outer coverage',y,n,'roots',total_prefixes,'prefixes',len(all_leaves),'leaves')
    else:print('INCOMPLETE',y,'outer coverage not claimed')
    return all_leaves

def witnesses(ls,y,write):
    out=[]
    moduli=primes(500)
    for s in sorted(ls,key=lambda s:(max(s),len(s),s)):
        a=math.prod(s)
        m=sum(a//p for p in s)-2*a
        assert m>0 and math.isqrt(m)**2<m
        # Alternative proof: propagate the product and derivative without division.
        for p in moduli:
            if pow(m,(p-1)//2,p)!=p-1 or p==2:continue
            f,d=1,0
            for q in s:f,d=f*q%p,(d*q+f)%p
            r=(d-2*f)%p
            assert m%p==r and all(k*k%p!=r for k in range(p))
            out.append((len(out)+1,max(s),len(s),p,r,' '.join(map(str,s))))
            break
        else:raise AssertionError(s)
    print('PASS terminal residues',len(ls),'leaves',sorted(Counter(t[3] for t in out).items()))
    print('largest prime counts',sorted(Counter(map(max,ls)).items()))
    if write:
        with (base/f'witness{y}.csv').open('w',newline='') as dst:
            tab=csv.writer(dst)
            tab.writerow(['id','pmax','count','modulus','residue','primes'])
            tab.writerows(out)

def main():
    args=argparse.ArgumentParser()
    args.add_argument('--partial',action='store_true',help='audit only recorded 613 segments')
    args.add_argument('--write',action='store_true')
    args=args.parse_args()
    prev=None
    for name,y,b,cut in [('b500',499,32,24),('b571',571,37,27),('b593',593,38,27),('b601',601,39,28)]:
        ls=cpu(name,y,b,cut)
        if prev is not None:assert {s for s in ls if max(s)<=old}==prev
        if y==593:assert sorted_run(593,37,30)==ls
        prev=ls
        old=y
    if args.partial:witnesses(prev,601,args.write)
    ls=sorted_run(613,39,32,args.partial)
    if args.partial:
        assert {s for s in ls if max(s)<=601}<=prev
        witnesses(ls,613,False)
        print('Complete through 601 only. Incomplete 613 runs excluded.')
    else:
        assert {s for s in ls if max(s)<=601}==prev
        witnesses(ls,613,args.write)
        print('Coverage, overlap and leaf checks passed. Inner solver is external computation.')
if __name__=='__main__':main()
