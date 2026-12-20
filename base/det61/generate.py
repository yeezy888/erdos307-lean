"""Generate witnesses. Lean checks the bounds and the exhaustive search independently.
Python 3 and python-flint 0.9.0. No file outside this folder is updated by default.
"""
import sys
from math import gcd,isqrt,prod
from pathlib import Path
from time import monotonic
import collections
ps=[p for p in range(2,800) if all(p%d for d in range(2,isqrt(p)+1))]
Z=prod(ps)
w=[Z//p for p in ps]
scale=10**18
goal=(2*scale-2)*Z
def visit(i,k,m,D):
    if (m+sum(w[i:i+k]))*scale<goal:return
    if not k:
        assert m*D%Z==0
        yield D,m*D//Z
        return
    yield from visit(i+1,k-1,m+w[i],D*ps[i])
    yield from visit(i+1,k,m,D)

from flint import fmpz_mat
def vec(C,U,B,hint=16):
    M=4*C
    E=U*U-M*C
    X=isqrt(E)
    T=isqrt(E+M*B)-X+1
    H=M*M
    a=X*X-E
    b=2*X
    w=hint*T
    P=[[H,0,0,0,0],[0,H,0,0,0],[M*a,M*b,M,0,0],
      [0,M*a,M*b,M,0],[a*a,2*a*b,2*a+b*b,2*b,1]]
    scales=[1]+[hint*T**i for i in range(1,5)]
    A=fmpz_mat([[x*y for x,y in zip(v,scales)] for v in P])
    R,L=A.lll(transform=True,delta=.925)
    for i in range(5):
        if not abs(int(R[i,0]))%H:continue
        m=min(int(R[i,0])%H,(-int(R[i,0]))%H)
        if m*hint>sum(abs(int(R[i,j])) for j in range(1,5)):
            u,v,r=map(int,L.tolist()[i][2:])
            if r<0:r,u,v=-r,-u,-v
            u%=M;v%=M
            coeff=[(u*s+v*t+r*z)%H for s,t,z in zip(P[2],P[3],P[4])]
            e=[min(x,H-x)*T**j for j,x in enumerate(coeff)]
            assert sum(e[1:])<e[0] and r.bit_length()<=267
            return (X,T,u,v,r)
    return (X,T,0,0,0)
def rect(C,U,X,j,B=10**41,height=150):
    L=11*C*C//(10**(height+1))+1
    G=L//B
    E=G+(2*C*L)//X+1
    M=2*C
    V=U+j*X
    # row choose near G, keeping strictly within the periods
    v,q,r,s=0,1,M,V%M
    best=None
    while s:
        b=(V*q+M//2)//M
        rem=abs(q*V-M*b)
        J=(G*rem+E*q)//M
        n=G//q+1
        if best is None or (J+1)*n<best[0]:
            best=((J+1)*n,q,b,J,n)
        if q>G*2:break
        t=r//s
        r,s=s,r%s
        v,q=q,v+t*q
    score,q,b,J,n=best
    inv=pow(b,-1,q)
    assert b*inv%q==1
    for k in range(-J,J+1):
        d=k*inv%q
        while d<=G:
            if d>0 and C%d==0:return (q,b,J,n,d)
            d+=q
    return (q,b,J,n,0)

def encode(C,U):
    X,T,u,v,r=vec(C,U,10**41)
    assert r+u+v>0
    bits=[384,160,384,384,192]
    values=[X,T,u,v,r]
    for j in [1,-1]:
        q,b,J,n,d=rect(C,U,X,j)
        assert d==0
        bits.extend([136,136])
        values.extend([q,pow(b,-1,q)])
        state['sieved']+=2*(J+1)*n
    assert sum(bits)==2048
    y=0
    for width,val in reversed(list(zip(bits,values))):
        assert 0<=val<2**width
        y=(y<<width)+val
    return y

root=Path(__file__).resolve().parent
header="""
/-! Generated replay blocks. Each 2048-bit witness is checked by 'leaf'. -/
namespace E307.Det
set_option maxRecDepth 18000
set_option maxHeartbeats 12500000
set_option exponentiation.threshold 4096
"""
state=collections.Counter()
blocks=[]
sample=[]
def split(i,k,m,d,ms=None):
    if ms is None:ms=list(visit(i,k,m,d))
    name='branch'+str(state['nodes'])
    state['nodes']+=1
    prefix=f'theorem {name} : Pass (suffix {i}) {k} {m} {d} :='
    if len(ms)<=80:
        data=0
        for C,U in reversed(ms):
            data=(data<<2048)+encode(C,U)
        state['certificates']+=len(ms)
        state['blocks']+=1
        s=prefix+f'\n  leaf 0x{data:x} (by decide +kernel)\n'
        if len(ms)>62 and len(sample)<4:sample.append(s)
        if state['blocks']%300==0:print(dict(state),flush=True)
    else:
        a=list(visit(i+1,k-1,m+w[i],d*ps[i]))
        assert ms[:len(a)]==a
        left=split(i+1,k-1,m+w[i],d*ps[i],a)
        right=split(i+1,k,m,d,ms[len(a):])
        s=prefix+f'\n  merge (p := {ps[i]}) (by decide +kernel) {left} {right}\n'
    blocks.append(s)
    return name

def save(name,text):
    path=root/(name+'.lean')
    if '--write' in sys.argv:path.write_text(text)
    else:assert path.read_text()==text

def main():
    start=monotonic()
    split(0,59,0,1)
    assert state['certificates']==49961
    print(dict(state))
    if '--sample' in sys.argv:
        (root.parent/'build/det61/Pilot.lean').write_text('import Coverage\n'+header+'\n'.join(sample)+'\nend E307.Det\n')
    base='Coverage'
    for j in range(0,len(blocks),320):
        name='Data%02d'%(1+j//320)
        text='import '+base+'\n'+header+'\n'.join(blocks[j:j+320])+'\nend E307.Det\n'
        if j+320>=len(blocks):text+='#print axioms E307.Det.branch0\n'
        save(name,text);base=name
        print(name,len(text),flush=True)
    print('complete',round(monotonic()-start,2))

if __name__=='__main__':
    assert __debug__
    main()

