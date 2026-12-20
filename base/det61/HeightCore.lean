import Gap
open Finset
namespace E307.Det

set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
set_option exponentiation.threshold 4096

/-! Two complementary deletions from a hypothetical solution. -/
section
variable {a b u v p q : ℕ}

theorem positive_gap (_ha : 0 < a) (hb : 0 < b) (hp : 0 < p)
    (h : p*u+a=b*q) (h' : q*v+b=a*p) :
    ∃ K, 0<K ∧ K+u*v=a*b ∧ K*p=b^2+a*v ∧ K*q=a^2+b*u := by
  have h1 : u*v*p + (b^2+a*v) = a*b*p := by
    calc
      _ = (p*u+a)*v + b^2 := by ring
      _ = b * (q*v+b) := by rw [h]; ring
      _ = _ := by rw [h']; ring
  have h2 : u*v*q + (a^2+b*u) = a*b*q := by
    calc
      _ = (q*v+b)*u + a^2 := by ring
      _ = a * (p*u+a) := by rw [h']; ring
      _ = _ := by rw [h]; ring
  have hu : u*v < a*b := by
    apply lt_of_mul_lt_mul_right _ hp.le
    have hb2 : 0 < b^2 := by positivity
    omega
  let K := a*b-u*v
  have he : K+u*v=a*b := by unfold K; omega
  refine ⟨K,by omega,he,?_,?_⟩
  · rw [←he,add_mul] at h1
    omega
  · rw [←he,add_mul] at h2
    omega

end

lemma small_side {a b d p K : ℕ} (ha : 0 < a) (hab : a ≤ b) (hd : d ≤ 2*b)
    (hC : a*b ≤ 10^114) (hK : limit < K)
    (hl : lengthBound (a*b) < a*K) (hp : K*p=b^2+a*d) :
    100*(a*p) ≤ 91*10^150 := by
  have hK₀ : 0 < K := lt_trans (by decide : 0 < limit) hK
  have hg : a ≤ 10^57 := root_mono ((Nat.mul_le_mul_left a hab).trans hC)
  have h₁ : 11*(a*b)*(a*b) ≤ scale*(a*K) := by
    unfold lengthBound at hl
    rw [mul_comm scale]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < scale)).mp (by omega) |>.le
  have h₂ : 2*(a*b)*a ≤ 10^133*K := by
    calc
      _ ≤ 2*10^114*10^57 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hC) hg
      _ ≤ 10^133*limit := by decide +kernel
      _ ≤ _ := Nat.mul_le_mul_left _ hK.le
  have h₃ : a^3*d ≤ 10^133*(a*K) := by
    calc
      _ ≤ a^3*(2*b) := Nat.mul_le_mul_left _ hd
      _ = (2*(a*b)*a)*a := by ring
      _ ≤ (10^133*K)*a := Nat.mul_le_mul_right _ h₂
      _ = _ := by ring
  have h₄ : 11*(a*p) ≤ scale+11*10^133 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos ha hK₀)
    calc
      _ = 11*(a*b)*(a*b)+11*(a^3*d) := by
        rw [show 11*(a*p)*(a*K)=11*a^2*(K*p) by ring,hp]; ring
      _ ≤ scale*(a*K)+11*(10^133*(a*K)) := Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h₃)
      _ = _ := by ring
  unfold scale at h₄
  omega

lemma mass_bound {P Q R : Bag} (hp : Primes P) (hq : Primes Q)
    (e : mass P * mass Q = 1) (hc : (P ∪ Q).card = 61) (hr : R ⊆ P) :
    5*N R ≤ 6*D R := by
  have ht := small66 (A := P ∪ Q) (fun p h => (mem_union.mp h).elim (hp p) (hq p)) (by omega)
  rw [show mass (P ∪ Q)=mass P+mass Q from sum_union (separated hp hq e)] at ht
  have hl := reciprocal_gap (u := 84/100) (r := 20259/10000)
    (show mass Q * mass P = 1 by rw [mul_comm,e]) (mass_nonneg Q)
    (by rw [add_comm]; exact ht.le) (by norm_num) (by norm_num)
  have hb := mass_mono hr
  have hu : mass R ≤ 6/5 := by linarith only [hl,hb,ht]
  have h₁ := mul_le_mul_of_nonneg_left hu (posD' (hp.sub hr)).le
  rw [ratio (hp.sub hr)] at h₁
  exact_mod_cast (show 5*(N R : ℚ) ≤ 6*D R by linarith only [h₁])

theorem finish_side {P Q : Bag} (hp : Primes P) (hq : Primes Q)
    (e : mass P * mass Q = 1) (hc : (P ∪ Q).card = 61)
    (hs : 100*D P ≤ 91*10^150) : D (P ∪ Q) < 10^300 := by
  have h := mass_bound hp hq e hc (Subset.refl P)
  rw [← exchange hp hq e] at h
  rw [show D (P ∪ Q)=D P*D Q from prod_union (separated hp hq e)]
  have ht : 50000*(D P*D Q) ≤ 6*(91*10^150)*(91*10^150) := by
    calc
      _ = 100*D P*(100*(5*D Q)) := by ring
      _ ≤ 100*D P*(100*(6*D P)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
      _ = 6*(100*D P)*(100*D P) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) hs
  omega

lemma remove {P Q W : Bag} {p q : ℕ} (hd : Disjoint P Q) (hh : p ∈ P) (hk : q ∈ Q)
    (hp : p ∉ W) (hq : q ∉ W) (he : P ∪ Q = insert p (insert q W)) :
    P.erase p ∪ Q.erase q = W := by
  ext x
  have h := Finset.ext_iff.mp he x
  simp only [mem_insert,mem_union] at h
  simp only [mem_erase,mem_union]
  by_cases hx : x = p
  · subst x
    simp [hp,disjoint_left.mp hd hh]
  by_cases hy : x = q
  · subst x
    simp [hq,disjoint_left.mp hd.symm hk]
  simp [hx,hy] at h ⊢
  exact h

theorem opposite (certs : All) {P Q W : Bag} {p q : ℕ} (hp : Primes P) (hq : Primes Q)
    (e : mass P*mass Q = 1) (hc : (P ∪ Q).card = 61) (hh : p ∈ P) (hk : q ∈ Q)
    (hu : p ∉ W) (hv : q ∉ W) (he : P ∪ Q = insert p (insert q W))
    (hcw : W.card = 59) (hs : 2-2/(B0 : ℚ) ≤ mass W)
    (hle : D (P.erase p) ≤ D (Q.erase q)) :
    D (P ∪ Q) < 10^300 := by
  have hd := separated hp hq e
  have hd' := hd.mono (erase_subset p P) (erase_subset q Q)
  have hg := hp.sub (erase_subset p P)
  have hf := hq.sub (erase_subset q Q)
  have hx : p*N (P.erase p)+D (P.erase p)=D (Q.erase q)*q := by
    rw [← splitN hp hh,splitD hk,exchange hp hq e]
  have hy : q*N (Q.erase q)+D (Q.erase q)=D (P.erase p)*p := by
    rw [← splitN hq hk,splitD hh,exchange hq hp (by rw [mul_comm,e])]
  obtain ⟨K,_,hK,hpK,_⟩ := positive_gap (posD hg) (posD hf) (hp p hh).pos hx hy
  have hew := remove hd hh hk hu hv he
  obtain ⟨hC,hlim,hlen⟩ := factor_bound certs hg hf hd' (by rw [hew,hcw]) (by rw [hew]; exact hs) hK
  have hb := mass_bound hq hp (by rw [mul_comm,e]) (by rw [union_comm,hc]) (erase_subset q Q)
  apply finish_side hp hq e hc
  rw [← splitD hh]
  exact small_side (posD hg) hle (by omega) hC hlim hlen hpK

theorem orient (certs : All) {P Q W : Bag} {p q : ℕ} (hp : Primes P) (hq : Primes Q)
    (e : mass P*mass Q = 1) (hc : (P ∪ Q).card = 61) (hh : p ∈ P) (hk : q ∈ Q)
    (hu : p ∉ W) (hv : q ∉ W) (he : P ∪ Q = insert p (insert q W))
    (hcw : W.card = 59) (hs : 2-2/(B0 : ℚ) ≤ mass W) :
    D (P ∪ Q) < 10^300 := by
  rcases le_total (D (P.erase p)) (D (Q.erase q)) with hl|hl
  · exact opposite certs hp hq e hc hh hk hu hv he hcw hs hl
  · rw [union_comm]
    exact opposite certs hq hp (by rw [mul_comm,e]) (by rw [union_comm,hc]) hk hh hv hu
      (by rw [union_comm,he,insert_comm]) hcw hs hl

theorem together {P Q W : Bag} {p q : ℕ} (hp : Primes P) (hq : Primes Q)
    (e : mass P*mass Q = 1) (hc : (P ∪ Q).card = 61) (hh : p ∈ P) (hk : q ∈ P)
    (he : P ∪ Q = insert p (insert q W)) (hw : Primes W) (hb : D W ≤ 10^124) :
    D (P ∪ Q) < 10^300 := by
  have hd := separated hp hq e
  have hf : Q ⊆ W := by
    intro r hr
    have ht := mem_union_right P hr
    rw [he,mem_insert,mem_insert] at ht
    rcases ht with h|h|h
    · subst r; exact (disjoint_left.mp hd hh hr).elim
    · subst r; exact (disjoint_left.mp hd hk hr).elim
    · exact h
  have h₁ := Nat.le_of_dvd (posD hw) (dvd_of_sub hf)
  rw [union_comm]
  exact finish_side hq hp (by rw [mul_comm,e]) (by rw [union_comm,hc]) (by omega)

theorem height_of_all (certs : All) {P Q : Bag} (hp : Primes P) (hq : Primes Q)
    (e : mass P * mass Q = 1) (hc : (P ∪ Q).card = 61) :
    D (P ∪ Q) < 10^300 := by
  obtain ⟨W,p,q,hpq,_,hu,hv,he,hcw,_,_,hb,_,ht⟩ := prepare61 hp hq e hc
  by_cases h : B0 ≤ p
  · obtain ⟨hw,hs,_⟩ := necessary61 hp hq e hu hv hpq.ne he hcw
      (by decide : 0 < B0) h (h.trans hpq.le)
    have hh : p ∈ P ∪ Q := by rw [he]; simp
    have hk : q ∈ P ∪ Q := by rw [he]; simp
    rcases mem_union.mp hh with hh | hh <;> rcases mem_union.mp hk with hk | hk
    · exact together hp hq e hc hh hk he hw hb
    · exact orient certs hp hq e hc hh hk hu hv he hcw hs
    · exact orient certs hp hq e hc hk hh hv hu (by rw [insert_comm,he]) hcw hs
    · rw [union_comm]
      exact together hq hp (by rw [mul_comm,e]) (by rw [union_comm,hc]) hh hk
        (by rw [union_comm,he]) hw hb
  · rcases ht with ht | ht
    · exact ht.trans (by decide +kernel)
    have h₁ : D W*p ≤ 10^124*B0 := Nat.mul_le_mul hb (le_of_not_ge h)
    have hz := ht.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ 2))
    unfold B0 at hz
    omega

end E307.Det
#print axioms E307.Det.height_of_all
#print axioms E307.Det.gap59_of_all

