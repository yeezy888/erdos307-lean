"""Small exact direct comparisons for both choices of the number of large primes."""
import itertools,sys,subprocess,math,random
from verify import primes,parse
from fractions import Fraction
assert __debug__
exe=sys.argv[1]
def run(args):
    r=subprocess.run([exe]+list(map(str,args)),capture_output=True,text=True,check=True)
    assert 'DONE ' in r.stdout
    ls=parse(r.stdout)
    assert len(ls)==len(set(ls))
    return set(ls)
def direct(mode,k,c,t,u,d):
    p=primes(c)
    q=[z for z in primes(t) if z>c]
    z=set()
    for a in itertools.combinations(p[1:],k-mode-1):
        for b in itertools.combinations(q,mode):
            x=(2,)+a+b
            if sum(i%4==1 for i in x)%4!=2:continue
            if sum(-(-10**16//i) for i in x)<u*10**16//d:continue
            m=math.prod(x)
            if all(pow(m//i,i//2,i)==1 for i in x[1:]):z.add(x)
    return z
allchecks=total=0
for c,t in [(19,41),(29,59),(37,61),(41,71)]:
    for k,u,d in [(5,3,4),(6,1,1),(7,5,4),(8,4,3),(9,3,2),(10,8,5),(11,7,4)]:
        for mode in [1,2]:
            n=k-mode
            p=primes(c)
            if len(p)<=n:continue
            ref=direct(mode,k,c,t,u,d)
            total+=len(ref)
            w=lambda p:-(-10**16//p)
            ub=sum(map(w,p[:n+1]))+mode*w(c+1)
            for bits in range(n):
                if ub-w(p[bits])>=u*10**16//d:continue
                for pre in (sorted({1,n//2,n}) if mode==1 else sorted({0,bits//2,bits})):
                    args=[mode,k,c,t,bits,pre,u,d]
                    sol=run(args)
                    assert sol==ref,(args,ref-sol,sol-ref)
                    allchecks+=1
                    if mode==2 and pre>1:
                        a=run(args+[0,2**(pre-1)])
                        b=run(args+[2**(pre-1),2**pre])
                        assert not a&b and a|b==ref
                        allchecks+=2
    print('PASS',c,t,'checks',allchecks,'direct leaves',total,flush=True)
print("OK",allchecks,total)
