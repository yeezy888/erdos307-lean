"""Project each core to a short circular interval of fixed-point subset sums.
No square roots in floating point. The discarded primes all divide A.
"""
from pathlib import Path
from math import isqrt, prod
from cores import PS, integer_data, enumerate_sets
import sys
ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT/'build/s61'
B = 1 << 64

def target(W, l=15, exponent=30):
    A = prod(PS[:l])
    assert W[:l] == tuple(PS[:l]) and A < B
    D,F = integer_data(W)
    Delta = F*F - 4*D*D
    assert Delta > 0 and 100*F < 201*D
    scale = A*B
    # floor(scale * (F - sqrt(Delta))/(2D))
    T = (scale*F - isqrt(scale*scale*Delta-1) - 1)//(2*D)
    assert 0 <= T < scale
    assert (scale*F-2*D*T)**2 >= scale*scale*Delta
    assert scale*F-2*D*(T+1) < 0 or (scale*F-2*D*(T+1))**2 < scale*scale*Delta
    den = 10**exponent * isqrt(Delta)
    width = (5*scale*D + den - 1)//den + (59-l)
    assert 59-l < width < (1 << 51)
    # Direct integer checks of the hypotheses of E307.bracket. Here
    # lo/scale < mass(G) < hi/scale is required for any valid split.
    lo,hi = T-width+(59-l), T+1
    K = D*scale*scale
    def f(z):return K-z*(F*scale-D*z)
    assert 0 <= lo <= hi and 2*hi*D<=F*scale
    assert 5*K < 10**exponent*f(lo) and f(hi)<=0
    return (T>>64,T % B,width,*W)

def main():
    OUT.mkdir(parents=True,exist_ok=True)
    l = int(sys.argv[1]) if len(sys.argv)>1 else 15
    exponent = int(sys.argv[2]) if len(sys.argv)>2 else 30
    assert exponent>=20
    rows=[target(W,l,exponent) for W in enumerate_sets()]
    name=OUT/f'targets-{l}-{exponent}.txt'
    name.write_text(''.join(' '.join(map(str,x))+'\n' for x in rows))
    print('A',prod(PS[:l]),'records',len(rows),'widths',min(x[2] for x in rows),max(x[2] for x in rows))
    assert len(rows)==49961

if __name__=='__main__':
    main()
