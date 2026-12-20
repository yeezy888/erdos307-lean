"""Integer and rational verification for the two tails of Q at level 63."""
from fractions import Fraction as F
from math import prod,isqrt,gcd
from itertools import accumulate
from pathlib import Path
from subprocess import run,PIPE
from collections import Counter
if not __debug__:
    raise RuntimeError("Assertions required.")
P=[n for n in range(2,20001) if all(n%i for i in range(2,isqrt(n)+1))]
def C(t):
    a,b=t.as_integer_ratio()
    largest=1
    while b:
        q,u=divmod(a,b)
        largest=max(largest,q)
        a,b=b,u
    return largest+2

def sets(q):
    d=6*q
    a=5*q+6
    T=F(d,a)
    L=T-F(2,20000)-2*T*T/200000
    ps=[p for p in P if d%p]
    K=1<<100
    B=[K//p for p in ps]
    S=list(accumulate(B,initial=0))
    lo=int(L*K)
    hi=int(T*K)
    arr=[]
    def dfs(n,i,m,W):
        if n==0:
            if lo<=m+56 and m<=hi:
                G=F(sum(W//t for t in arr),W)
                f=T-G
                if 0<f<=T-L:yield (W,f,G)
            return
        while i+n<=len(ps) and m+S[i+n]-S[i]+56>=lo:
            arr.append(ps[i])
            yield from dfs(n-1,i+1,m+B[i],W*ps[i])
            arr.pop()
            i+=1
    yield from dfs(56,0,0,1)

K=1<<96
YMAX=7*10**15
XMAX=2*10**8
WMIN=3*10**111
CBOUND=10**6
assert WMIN>CBOUND*10**5*(3*2**81)**3*XMAX*YMAX
data=[]
entries=[]
for q in (5,7):
    d=6*q
    a=5*q+6
    T=F(d,a)
    assert d*d*(a+1)<100000 and 2*T*T<3
    stats=Counter()
    for W,f,G in sets(q):
        stats['W']+=1
        c=C(G)
        D=c*d*d*(a+1)
        # W<=D*r^3*x*y follows by comparing G with dr/(ar+d) -1/x-1/y.
        # When r<y, eta<1/y and y<=2*c*(ar+d)^2*x^2.
        scale=2*c*(a+1)**2*D
        M=5//f
        assert W>WMIN and c<CBOUND and M<XMAX and f>F(2,10**8)
        # r < x < y
        rmin=max(200001,int(T*T/f-T)+1)
        h=f-F(d*d,a*(a*rmin+d))
        assert h>0
        X=3//h
        assert W>scale*M**5*X**3
        # x < r < y
        L=max(20001,1//f+1)
        if L>M:continue
        x=L
        direct=0
        while x<=M:
            g=f-F(1,x)
            R=4//g
            if W>scale*M**3*R**5:break
            # For the exceptional leading x, use the least allowed integer r.
            rmin=max(200001,x+1,int(T*T/g-T)+1)
            h=g-F(d*d,a*(a*rmin+d))
            assert h>0
            Y=2//h
            assert W>D*R**3*x*Y
            direct+=1
            x+=1
        stats['direct']+=direct
        stats['direct_sets']+=int(direct>0)
        # x < y < r
        assert 4//(f-F(1,L))<=YMAX
        floor_f=int(K*f)
        assert floor_f*L>K+(1<<15)*L
        entries.append((len(data),floor_f>>64,floor_f%(1<<64),L,M))
        data.append((q,W,f,G))
    print("q",q,dict(stats),flush=True)
text=str(len(entries))+"\n"+''.join(' '.join(map(str,v))+'\n' for v in entries)
sieve=Path(__file__).resolve().with_name('n56_sieve')
answer=run([str(sieve)],input=text,text=True,capture_output=True,check=True)
print(answer.stderr.strip(),flush=True)
counts=Counter()
for row in answer.stdout.splitlines():
    i,x,l,u=map(int,row.split())
    q,W,f,G=data[i]
    d=6*q
    a=5*q+6
    # For each p dividing d, S(Q) must be congruent to p mod p^2.
    # Reconstruct the last prime y modulo d^2.
    c=next(v for v in range(d*d) if all((v-p)%(p*p)==0 for p in (2,3,q)))
    counts['windows']+=1
    counts['pairs']+=u-l+1
    if gcd(x,d*W)!=1:continue
    v=c-G.numerator*pow(G.denominator,-1,d*d)-pow(x,-1,d*d)
    if gcd(v,d)!=1:continue
    y0=pow(v,-1,d*d)
    for y in range(l+(y0-l)%(d*d),u+1,d*d):
        counts['residues']+=1
        B=W*x*y
        Bdot=G.numerator*x*y+W*(x+y)
        assert Bdot%d==0
        X=Bdot//d
        assert (B-a*X)%d==0
        Y=(B-a*X)//d
        disc=Y*Y-4*X
        assert disc<0 or isqrt(disc)**2!=disc
print("Remainder",dict(counts))
print("Passed")
