"""Check Qiao's index-41 data and emit two logically separate obstructions.
The first is self-contained in Lean. The second needs the external gcd.
Source: YichengQiao/erdos307-lean @ 658eb1e6cb684bc5d8566e3a02014aaf78da282d
research/2026-12/computations/squarefree-halves. Hashes from SHA256SUMS.
"""
from pathlib import Path
from math import prod, gcd, isqrt
from hashlib import sha256
import sys, json
here=Path(__file__).resolve().parent
d=json.loads((here/'parameters.json').read_text())
m=d['residue']+41*d['period']
Y=5*m*m-2
assert len(str(Y))==2221 and sha256(str(Y).encode()).hexdigest()==d['subject_sha256']
if '--upstream' in sys.argv:
    from urllib.request import urlopen
    url=('https://raw.githubusercontent.com/YichengQiao/erdos307-lean/'
         '658eb1e6cb684bc5d8566e3a02014aaf78da282d/research/2026-12/computations/squarefree-halves/')
    def read(name,digest):
        with urlopen(url+name,timeout=60) as f: raw=f.read()
        if sha256(raw).hexdigest()!=digest: raise ValueError(name)
        return json.loads(raw)
    seed=read('mass-seed.json','aa8edc94481d79ebb4d67f6266671fdbf3919034c735dab7b2f48e5043ff844c')
    data=read('mass-candidate.json','a4937f7d560220847322e024b300b3341ef9b21603cc0b41f50b864fd611c8dd')
    assert seed['q']==3 and data['index']==41 and data['y']==Y
    assert all(seed[k]==d[k] for k in ('residue','period')) and seed['groups'][:2]==d['groups']
    print('Index-41 numerical parameters match the two pinned upstream files.')
def values(i):
    side=5*m+4*i-2
    R,rem=divmod(side,prod(d['groups'][i]))
    assert rem==0
    C,rem=divmod(5*Y+6,R)
    assert rem==0 and gcd(R,C)==1
    n=(6*Y*pow(C,-1,R))%R
    assert 0<n<R and C*n%R==6*Y%R
    return R,C,n
R,C,n=values(0)
L=5749145064350333
assert (R-1)%L==0
x=pow(2,(R-1)//L,R)
assert gcd(x-1,R)==1 and pow(x,L,R)==1
assert R<L**54 and 53*R<n*L
R2,C2,n2=values(1)
B=28485204464640
assert R2<B**62 and 61*R2<n2*B
def render():
    a=['''import OrderGate

/-! Qiao's index 41, read from the numerical input by means
    of the published file hashes. Neither the ECPP proof of Y nor the large
    trial-division computation is needed by exclude_index41. -/
namespace E307.Index41
open Finset Cert
set_option maxRecDepth 64000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
''']
    cert={int(p):v for p,v in json.loads((here/'lucas.json').read_text()).items()}
    for p,(b,f) in sorted(cert.items()):
        assert prod(f)==p-1 and pow(b,p-1,p)==1 and all(pow(b,(p-1)//q,p)!=1 for q in f)
        proof='nil_primes'
        for q in reversed(f):
            if q<100:
                assert 1<q and all(q%i for i in range(2,isqrt(q)+1))
                leaf=f'(by decide +kernel : Nat.Prime {q})'
            else:
                assert q in cert and q<p
                leaf=f'node{q}'
            proof=f'(cons_prime {leaf} {proof})'
        a.append(f'''theorem node{p} : Nat.Prime {p} :=
  certify {p} {b} {p.bit_length()} {f}
    (by decide +kernel) (by decide +kernel)
    {proof}
    (by decide +kernel) (by decide +kernel)
''')
    a.append(f'''def subject : ℕ := {Y}
def parameter : ℕ := {m}
def left : Bag := {{2, 3, subject}}
def residual : ℕ := {R}
def complement : ℕ := {C}
def required : ℕ := {n}
def witnessMinusOne : ℕ := {x-1}

theorem identify : subject + 2 = 5 * parameter^2 ∧
    parameter = {d["residue"]} + 41 * {d["period"]} ∧
    5 * parameter = residual * ({d["groups"][0]} : List ℕ).prod + 2 := by
  decide +kernel

/-- The specified product and numerator are incompatible, even before
    assuming anything about primality of the 2221-digit left-hand entry. -/
theorem no_partner (Q : Bag) (hq : Primes Q) (hD : D Q = 5*subject+6)
    (hN : N Q = 6*subject) : False := by
  apply order_obstruction (R := residual) (C := complement) (n := required)
    (L := {L}) (k := {L.bit_length()}) (t := witnessMinusOne) (j := 53) hq
  · decide +kernel
  · rw [hD]; decide +kernel
  · rw [hN]; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact node{L}
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem values : N left = 5 * subject + 6 ∧ D left = 6 * subject := by
  decide +kernel

/-- Direct statement for the rational number, even without any
    primality hypothesis on the 2221-digit integer. -/
theorem no_reciprocal_partner (Q : Finset ℕ) (hq : ∀ q ∈ Q, Nat.Prime q) :
    (1/2 + 1/3 + 1/(subject : ℚ)) * (∑ q ∈ Q, 1 / (q : ℚ)) ≠ 1 := by
  intro h
  change (1/2 + 1/3 + 1/(subject : ℚ)) * mass Q = 1 at h
  have hs : 0 < (subject : ℚ) := by
    exact_mod_cast (by decide +kernel : 0 < subject)
  have he : 6 * (subject : ℚ) * (1/2 + 1/3 + 1/(subject : ℚ)) = 5*subject+6 := by
    field_simp
    ring
  have hq' : (5*(subject : ℚ)+6) * N Q = (6*(subject : ℚ)) * D Q := by
    rw [← ratio hq, ← he]
    calc
      _ = 6 * (subject : ℚ) * D Q * ((1/2 + 1/3 + 1/(subject : ℚ)) * mass Q) := by ring
      _ = _ := by rw [h,mul_one]
  have eq : (5*subject+6)*N Q = (6*subject)*D Q := by exact_mod_cast hq'
  have cop : Nat.Coprime (5*subject+6) (6*subject) := by decide +kernel
  have hd : D Q = 5*subject+6 := by
    apply Nat.dvd_antisymm
    · exact (reduced hq).dvd_of_dvd_mul_right
        (eq.symm ▸ dvd_mul_left (D Q) (6*subject) : D Q ∣ (5*subject+6)*N Q)
    · exact cop.dvd_of_dvd_mul_left (eq ▸ dvd_mul_right (5*subject+6) (N Q))
  apply no_partner Q hq hd
  rw [← hd,mul_comm (6*subject)] at eq
  exact Nat.eq_of_mul_eq_mul_left (posD hq) eq

/-- All finite right sets of primes are excluded, regardless of size. -/
theorem exclude_index41 (Q : Finset ℕ) (hq : ∀ q ∈ Q, Nat.Prime q) :
    (∑ p ∈ left, 1 / (p : ℚ)) * (∑ q ∈ Q, 1 / (q : ℚ)) ≠ 1 := by
  have h : (∑ p ∈ left, 1 / (p : ℚ)) = 1/2 + 1/3 + 1/(subject : ℚ) := by
    unfold left
    rw [sum_insert (by decide +kernel : (2 : ℕ) ∉ ({{3,subject}} : Finset ℕ)),
        sum_insert (by decide +kernel : (3 : ℕ) ∉ ({{subject}} : Finset ℕ)), sum_singleton]
    rw [← add_assoc]
    norm_num
  rw [h]
  exact no_reciprocal_partner Q hq

/- Independent second obstruction through the other factor. -/
def residualV : ℕ := {R2}
def complementV : ℕ := {C2}
def requiredV : ℕ := {n2}

theorem via_sieve (sieve : Nat.Coprime residualV (Nat.factorial {B}))
    (Q : Bag) (hq : Primes Q) (hD : D Q = 5*subject+6)
    (hN : N Q = 6*subject) : False := by
  apply no_small_from_factorial sieve
  apply forced_divisor (R := residualV) (C := complementV) (n := requiredV)
    (k := 61) hq
  · decide +kernel
  · rw [hD]; decide +kernel
  · rw [hN]; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end E307.Index41
#print axioms E307.Index41.identify
#print axioms E307.Index41.no_partner
#print axioms E307.Index41.no_reciprocal_partner
#print axioms E307.Index41.exclude_index41
#print axioms E307.Index41.via_sieve
''')
    return '\n'.join(a)

if __name__=='__main__':
    if not __debug__: raise RuntimeError('assertions required')
    p=here.parent/'lean'/'Candidate41.lean'
    text=render()
    if '--check' in sys.argv:assert p.read_text()==text
    else:p.write_text(text)
    if '--write-modulus' in sys.argv:
        path=here.parent/'build/c41'
        path.mkdir(parents=True,exist_ok=True)
        (path/'residualV.txt').write_text(str(R2)+'\n')
    print('Index 41. Exact identity checks passed. Digits of Y, R, R2:',len(str(Y)),len(str(R)),len(str(R2)))
    print('Order:',L,'| R-1; gcd(x-1,R) =',gcd(x-1,R),'and x^L mod R =',pow(x,L,R))
    print('R < L^54, 53 R < n L. The second obstruction requires gcd(R2,B!)=1 for B =',B)
