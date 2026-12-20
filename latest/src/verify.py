"""Direct checks. Run on one or more completed smooth.cpp or GPU logs."""
import argparse
import math
from pathlib import Path
from collections import Counter

def primes(x):
    return [p for p in range(2,x+1) if all(p%i for i in range(2,math.isqrt(p)+1))]

def check(s,num=2,den=1):
    s=tuple(s)
    assert s[0]==2 and tuple(sorted(set(s)))==s
    assert all(p>=2 and all(p%t for t in range(2,math.isqrt(p)+1)) for p in s)
    assert sum(p%4==1 for p in s)%4==2
    f=math.prod(s)
    fp=sum(f//p for p in s)
    assert all(pow(f//p,(p-1)//2,p)==1 for p in s[1:])
    if den*fp<num*f:
        scale=10**16
        assert sum(-(-scale//p) for p in s)>=num*scale//den
        return "roundoff"
    if fp<2*f:
        return "light"
    m,n=fp-2*f,fp+2*f
    u,v=math.isqrt(m),math.isqrt(n)
    if u*u!=m: return "minus_not_square"
    if v*v!=n: return "plus_not_square"
    assert (v+u)%2==0
    a,b=(v+u)//2,(v-u)//2
    assert a*b==f
    ap=sum(a//p for p in s if a%p==0)
    bp=sum(b//p for p in s if b%p==0)
    assert (ap-b)%a==0 and (bp-a)%b==0
    print('DOUBLE SQUARE',s,'a,b,ap,bp',a,b,ap,bp)
    return "solution" if ap==b and bp==a else "shift"

def parse(s):
    return [tuple(map(int,l.split()[1:])) for l in s.splitlines() if l.startswith("LEAF ")]

def brute(bound,num,den):
    P=primes(bound)
    den0=math.prod(P)
    terms=[den0//p for p in P]
    C=sum(terms)*den-num*den0
    res=set()
    def f(i,c,prod,mask):
        if c<0:return
        if i==0:
            if sum(v%4==1 and mask>>k&1 for k,v in enumerate(P))%4!=2: return
            if all(pow(prod//p,p//2,p)==1 for k,p in enumerate(P[1:],1) if mask>>k&1):
                res.add(tuple(p for k,p in enumerate(P) if mask>>k&1))
            return
        f(i-1,c,prod*P[i],mask|1<<i)
        if c>=den*terms[i]:f(i-1,c-den*terms[i],prod,mask)
    f(len(P)-1,C,2,1)
    return res

def test(cmd):
    import subprocess
    for x,u,v in [(43,11,10),(59,13,10),(79,14,10),(89,15,10),(101,155,100),(139,169,100),(167,178,100),(211,189,100),(293,199,100),(307,2,1)]:
        ref=brute(x,u,v)
        opt=[]
        for g in [0,1,3]:
            b=(len(primes(x))-1)//3
            args=[cmd,x,b,g,b//2,3,0,1,1,u,v]
            s=subprocess.check_output(list(map(str,args)),text=True)
            assert 'DONE' in s
            hits=parse(s)
            assert len(hits)==len(set(hits))
            out={t for t in hits if check(t,u,v)!='roundoff'}
            if out!=ref:raise ValueError((args,ref-out,out-ref))
            opt.append(len(out))
        print('PASS',x,u,v,len(ref),opt,flush=True)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--test')
    parser.add_argument('logs',nargs='*')
    args=parser.parse_args()
    if args.test:test(args.test)
    hits=set()
    if not args.logs:return
    stat=Counter()
    for name in args.logs:
        raw=Path(name).read_text()
        done=[l for l in raw.splitlines() if l.startswith('DONE ')]
        assert len(done)==1,(name,done)
        row=dict(t.split('=',1) for t in done[0].split()[1:] if '=' in t)
        h=parse(raw)
        assert len(h)==int(row['leaves'])
        for s in h:
            assert max(s)<=int(row['max']) and s not in hits
            hits.add(s)
            stat[check(s)]+=1
    print('VERIFIED',len(args.logs),'files',len(hits),'distinct leaves',dict(stat))
    if hits:
        print('size', min(map(len,hits)),max(map(len,hits)),'largest-prime counts',sorted(Counter(map(max,hits)).items()))
        print('smallest log10 height among leaves',math.log10(min(map(math.prod,hits))))
        print('smallest exact reciprocal mass among leaves',min(math.fsum(1/p for p in h) for h in hits))
    assert not stat['solution'], "Inspect the two derivative equalities."
if __name__=='__main__':main()
