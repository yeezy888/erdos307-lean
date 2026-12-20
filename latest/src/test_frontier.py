"""Small independent comparison, including both table orientations and chunking."""
import itertools,subprocess,sys
from verify import primes,parse
from audit_volume import aggregate
from math import prod
assert __debug__
def direct(k,H,lo,top):
    ps=primes(top)
    out=set()
    for v in itertools.combinations(ps[1:],k-1):
        if v[-1]<lo:continue
        y=(2,)+v
        if sum(x%4==1 for x in y)%4!=2:continue
        F=prod(y)
        if any(pow(F//x,(x-1)//2,x)!=1 for x in v):continue
        w,c=aggregate(y)
        if c<=H*3483295:out.add(y)
    return out
def test(binary):
    total=0
    for k in (4,6,8,10,12,15):
        lo,top=primes(150)[k+1],73
        for H in (k,k*2):
            answer=direct(k,H,lo,top)
            for a,b in ((.01,0),(0,3),(0.2,2),(1,1)):
                lines=subprocess.check_output([binary,*map(str,[k,H,lo,top,a,b,'test',301])],text=True)
                got=parse(lines)
                assert len(got)==len(set(got)) and set(got)==answer,(k,a,b,answer-set(got),set(got)-answer)
                total+=1
            print('pass',k,H,lo,top,len(answer),'terminals')
    print('PASS small cases',total)
if __name__=='__main__':test(sys.argv[1])

