import DiffWalk

/-! From an original solution to the collaborator's remaining walk. -/
namespace E307.Diff
open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {x y a b u v p q K t : ℕ}


theorem remove_two {S T : Bag} (hs : Primes S) (ht : Primes T)
    (ha : D S=a) (hb : D T=b) (h₁ : N S = x*a+b) (h₂ : N T=v)
    (hb' : 1<b) (hv : 0<v) (pp : Nat.Prime p)
    (h3 : a=2*b+v) (h4 : x*p+1=b^2) (h5 : 2*p=1+a*v) : False := by
  obtain ⟨he,hv',hx⟩ := two_endpoint hb' hv pp h3 h4 h5
  have hb2 : b=2 := adjacent (hb ▸ unit_num ht (h₂.trans hv')) pp he
  have ha5 : D S=5 := by omega
  have hn : N S=7 := by
    have hx1 : x=1 := by omega
    rw [h₁,hx1,one_mul]
    omega
  have h := Joint.lift hs (by decide : Nat.Prime 5) (by simp [ha5])
  rw [ha5,hn] at h
  exact (by decide : ¬(5*7 ≡ 5 [MOD 5^2])) h

structure Realized (S T : Bag) (p q : ℕ) : Prop where
  gap : 1+N S*N T = D S*D T
  ep : p=D T^2+D S*N T
  eq : q=D S^2+D T*N S
  path : ∃ x j, 0<x ∧ Joint.Branch x j S T

theorem core {S T : Bag} (hs : Primes S) (ht : Primes T)
    (da : D S=a) (db : D T=b) (nu : N S=u) (nv : N T=v)
    (hu : 0<u) (hv : 0<v)
    (pp : Nat.Prime p) (pq : Nat.Prime q)
    (hab : Nat.Coprime a b) (hpa : Nat.Coprime a p) (hqb : Nat.Coprime b q)
    (h : p*u+a=b*q) (h' : q*v+b=a*p) (hpq : p<q) (hit : a*b ∣ q-p) :
    Realized S T p q := by
  have ha : 1<a := by rw [←da]; exact more hs (nu.symm ▸ hu)
  have hb : 1<b := by rw [←db]; exact more ht (nv.symm ▸ hv)
  obtain ⟨t,ht'⟩ := hit
  have he : q=p+a*b*t := by omega
  have ht0 : 0<t := by
    by_contra! h0
    rw [show t=0 by omega,mul_zero] at he
    omega
  obtain ⟨x,hx,hxu,hxp⟩ := left_offset (by omega) hb pp.pos ht0 hpa h he
  obtain ⟨y,hy,hya,hyq,hdiv⟩ := right_offset (by omega) pq.pos hqb h' he
  obtain ⟨K,hK,hkv,hkp,hkq⟩ := SumCase.positive_gap (by omega) (by omega) pp.pos h h'
  have hyt : y*p=1+a*v*t := by
    rw [he] at hyq
    nlinarith only [hyq,congrArg (fun n => a*n*t) hya]
  have eqk : K*t=x+y := by
    apply Nat.eq_of_mul_eq_mul_right pp.pos
    nlinarith only [hxp,hyt,congrArg (fun n => n*t) hkp]
  have cap : K≤x+y := by
    rw [← eqk]
    simpa using Nat.mul_le_mul_left K (show 1≤t from ht0)
  have eqf : K+x*a^2=y*b^2+x*y*a*b := by
    rw [hxu] at hkv
    nlinarith only [hkv,congrArg (fun n => b*n) hya,congrArg (fun n => x*a*n) hya]
  have rel : ∀ z : ℕ, z ∣ a → z ∣ b → z=1 :=
    fun _ a' b' => (hab.coprime_dvd_left a').eq_one_of_dvd b'
  have hf : Form x y a b K := ⟨hx,hy,by omega,by omega,hK,cap,eqf,rel,hdiv⟩
  rcases descend hf with ⟨hy2,heK⟩|⟨hy1,heK,path⟩
  · rw [hy2,heK] at eqk
    have ht1 : t=1 := Nat.eq_of_mul_eq_mul_left (show 0<x+2 by omega) (by rw [eqk,mul_one])
    rw [hy2] at hya
    rw [ht1,one_mul] at hxp
    rw [ht1,hy2,mul_one] at hyt
    exact (remove_two hs ht da db (nu.trans hxu) nv hb hv pp hya hxp hyt).elim
  rw [hy1,one_mul] at hya hyq
  rw [heK,hy1,one_mul] at eqk
  rw [eqk] at hyq
  rw [heK,one_mul] at hkp hkq
  rw [heK] at hkv
  refine ⟨by rw [nu,nv,da,db,hkv],by rw [nv,da,db,hkp],by rw [nu,da,db,hkq],?_⟩
  obtain ⟨j,hj⟩ := make_branch hs ht hx (by rw [da];exact ha)
    (by rw [nu,da,db,hxu]) (by rw [nv,da,db,hya,add_comm])
    pp pq (by rw [nv,da,db,hkp]) (by rw [da,hyq]) (by rw [da,db];exact path)
  exact ⟨x,j,hx,hj⟩

def Hit (P Q : Bag) (p q : ℕ) : Prop :=
  p ∈ P ∧ q ∈ Q ∧ p<q ∧ D (P.erase p)*D (Q.erase q) ∣ q-p

theorem realize {P Q : Bag} (hp : Primes P) (hq : Primes Q) (e : mass P*mass Q=1)
    (hit : Hit P Q p q) : Realized (P.erase p) (Q.erase q) p q := by
  obtain ⟨h,k,lt,hk⟩ := hit
  have hg := hp.sub (erase_subset p P)
  have hh := hq.sub (erase_subset q Q)
  have hc : (D (P.erase p)).Coprime (D (Q.erase q)) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro i hi
    apply Nat.coprime_prod_right_iff.mpr
    intro j hj
    exact (Nat.coprime_primes (hg i hi) (hh j hj)).mpr (by
      rintro rfl
      exact disjoint_left.mp (separated hp hq e) (mem_erase.mp hi).2 (mem_erase.mp hj).2)
  have e' := (mul_comm _ _).trans e
  exact core hg hh rfl rfl rfl rfl
    (SumCase.nontrivial hp hq e h k) (SumCase.nontrivial hq hp e' k h)
    (hp p h) (hq q k) hc (SumCase.cofactor hp h) (SumCase.cofactor hq k)
    (SumCase.cross hp hq e h k) (SumCase.cross hq hp e' k h) lt hk

#print axioms realize
end E307.Diff
