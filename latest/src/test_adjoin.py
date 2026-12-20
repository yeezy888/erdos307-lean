from itertools import combinations
from math import prod
from functools import lru_cache
@lru_cache(None)
def bitcost(p):return (p**(1<<20)).bit_length()-1
from verify import primes,parse
from pathlib import Path
import random,subprocess,sys
assert __debug__
exe=sys.argv[1]
flex="--flex" in sys.argv
S=10**16
d=Path(__file__).resolve().parent.parent
calls=0
def direct(k,h,q,last,top,u,v):
    ref=set()
    ps=primes(top)
    # Deliberately use a different, exact definition of the log bounds.
    weight={p:(p**(1<<13)).bit_length()-1 for p in ps}
    for p in ps:
        z=weight[p]
        assert z*128<=bitcost(p)
        weight[p]=bitcost(p)
    for tail in combinations(ps[1:],k-1):
        if tail[-1]<last:continue
        s=(2,)+tail
        if sum(p%4==1 for p in s)%4!=2:continue
        if sum(-(-S//p) for p in s)<(u*S)//v:continue
        if sum(weight[p] for p in s)>h*3483295:continue
        m=prod(s)
        if all(pow(m//p,p//2,p)==1 for p in tail):ref.add(s)
    return ref
def check(cmd,ref,attempt=False):
    global calls
    if flex:
        k,h,b,low,top,cap,u,v,seed=cmd
        vals=sorted({k-1,b,min(len(primes(low-1)),(k+b)//2+seed//3),len(primes(low-1))})
        if seed==0:vals=[k-1,b]
        cmd=(k,h,",".join(map(str,vals)),low,top,cap,u,v)
    run=subprocess.run([exe]+list(map(str,cmd)),text=True,capture_output=True)
    if attempt and run.returncode==3 and 'CAP r=' in run.stdout:return False
    assert run.returncode==0,(cmd,run.stderr[-600:])
    out=parse(run.stdout)
    assert len(set(out))==len(out)==len(ref) and set(out)==ref,(cmd,ref-set(out),set(out)-ref)
    assert 'DONE' in run.stdout
    calls+=1
    return run.stdout.count('JOIN')>run.stdout.count('STEP')
def main():
    rng=random.Random(307)
    count=0
    assert (10**(1<<20)).bit_length()==3483295
    for k,h,b,low,top,u,v in [(5,6,6,17,53,7,10),(6,8,7,23,67,9,10),(6,7,8,23,67,1,1),(8,9,9,31,67,9,10),(9,12,10,31,67,10,10),(7,10,9,37,71,11,10)]:
        ref=direct(k,h,b,low,top,u,v)
        for t in (k,b,len(primes(low-1))):
            check((k,h,t,low,top,50000,u,v,rng.choice([0,2,6,8])),ref)
            for cap in (7,11,13,16,23,28,37,41,61,107,167,211,307,401,601):
                if check((k,h,t,low,top,cap,u,v,0),ref,True):count+=1;break
        print('DIRECT',k,h,low,top,u,v,len(ref),'PASS',flush=True)
    assert count
    print('successful comparisons',calls,'two-pass joins tested',count)
    full=set(parse((d/'evidence/c139.log').read_text()))
    assert len(full)==74
    for k in range(2,len(primes(139))+1):
        ref={s for s in full if len(s)==k}
        seen=set()
        for j in range(k,len(primes(139))+1):
            # The interval must begin strictly after the cut. A support of
            # exactly the first k primes is tested separately.
            if j==k and not flex:continue
            low=primes(139)[j-1]
            b=min(j-1,max(k,(j+k)//2-1))
            sub={s for s in ref if s[-1]==low}
            check((k,85,b,low,low,1000000,16,10,5),sub)
            seen.update(sub)
        assert seen|{s for s in ref if s[-1]==primes(139)[k-1]}==ref
    print('139 regression on individual maxima PASS',calls,'checks')
if __name__=='__main__':main()
