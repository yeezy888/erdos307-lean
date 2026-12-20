import HeightProduct
import Level61
import Four

/-! A finite height for the entire 61-prime level, without enumeration. -/
namespace E307
open Finset
set_option exponentiation.threshold 4096
set_option maxHeartbeats 2000000

theorem det_height {W : Bag} {u : ℕ} (hw : Primes W) (h : NearSplit W u) :
    5*u ≤ 12 * D W := by
  obtain ⟨G,H,hw',hd,_,hpos,hcap,_⟩ := h
  have hg : Primes G := hw.sub (by rw [← hw']; exact subset_union_left)
  have hh : Primes H := hw.sub (by rw [← hw']; exact subset_union_right)
  have hp : D W = D G * D H := by rw [← hw']; exact prod_union hd
  have hn : (D W : ℚ) * (mass G * mass H) = ((N G * N H : ℕ) : ℚ) := by
    rw [hp,Nat.cast_mul,Nat.cast_mul,← ratio hg,← ratio hh]
    ring
  have he : (D W : ℚ) * (1 - mass G * mass H) = (D W : ℚ) - ((N G * N H : ℕ) : ℚ) := by
    rw [mul_sub,mul_one,hn]
  have h1 : 1 ≤ (D W : ℚ) * (1 - mass G * mass H) := by
    have hz := mul_pos (posD' hw) hpos
    rw [he] at hz ⊢
    have hlt : N G * N H < D W := by exact_mod_cast (sub_pos.mp hz)
    have hu : ((N G * N H : ℕ) : ℚ) + 1 ≤ (D W : ℚ) := by
      exact_mod_cast Nat.succ_le_of_lt hlt
    linarith
  have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℚ) u)
  have h3 := mul_le_mul_of_nonneg_left hcap (posD' hw).le
  exact_mod_cast (show 5*(u : ℚ) ≤ 12 * D W by linarith only [h2,h3])

theorem minprod4 {A : Bag} (ha : Primes A) (hc : 4 ≤ A.card) : 210 ≤ D A := by
  let R := pool 2 8
  have hr : R.card = 4 ∧ D R = 210 := by decide +kernel
  have hv : (R \ A).card ≤ (A \ R).card := by
    have h := card_sdiff_add_card_inter R A
    have h' := card_sdiff_add_card_inter A R
    rw [inter_comm,hr.1] at h
    omega
  have h1 : D (R \ A) ≤ 7^(R \ A).card := by
    apply prod_le_pow_card
    intro p hp
    have h := (fits (lo := 2) (hi := 8) (mem_sdiff.mp hp).1).2
    omega
  have h2 : 7^(A \ R).card ≤ D (A \ R) := by
    apply pow_card_le_prod
    intro p hp
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hp
    exact le_of_not_gt (fun h => hn (covers (ha p hm) (ha p hm).two_le (by omega)))
  have h3 := h1.trans ((Nat.pow_le_pow_right (by decide : 0 < 7) hv).trans h2)
  rw [← hr.2,← partsD R A,← partsD A R,inter_comm]
  exact Nat.mul_le_mul_right _ h3

theorem tail_side61 {P Q : Bag} {v : ℕ} (hp : Primes P) (hq : Primes Q)
    (e : mass P * mass Q = 1) (hc : (P ∪ Q).card = 61)
    (hv : v ∈ P) (hb : 1000 ≤ v) :
    210 ≤ D (P.erase v) ∧ 5 * D P ≤ 6 * D Q := by
  have ha : Primes (P ∪ Q) := fun p hm => (mem_union.mp hm).elim (hp p) (hq p)
  have hu := small66 ha (by omega)
  rw [show mass (P ∪ Q) = mass P + mass Q from sum_union (separated hp hq e)] at hu
  have hl := reciprocal_gap (u := 84/100) e (mass_nonneg P) hu.le (by norm_num) (by norm_num)
  constructor
  · have hg := hp.sub (erase_subset v P)
    apply minprod4 hg
    by_contra! hh
    have h3 : (P.erase v).card ≤ 2 := by
      have h4 : P.card ≠ 4 := by
        intro h4
        have := four_force_68 P Q hp hq h4 e
        omega
      have := card_erase_add_one hv
      omega
    have h : mass (P.erase v) ≤ 5/6 := by
      have h0 := cut (lo := 2) (hi := 5) (by decide) (by decide) hg (fun p h => (hg p h).two_le)
      have hr : (pool 2 5).card = 2 ∧ mass (pool 2 5) = 5/6 := by decide +kernel
      rw [hr.1,hr.2] at h0
      push_cast at h0
      have h3' : ((P.erase v).card : ℚ) ≤ 2 := by exact_mod_cast h3
      linarith only [h0,h3']
    have h1 : 1/(v : ℚ) ≤ 1/1000 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hb)
    linarith only [h, h1, hl, splitMass hv]
  · have h : (D P : ℚ) * mass P = D Q := by rw [ratio hp, exchange hp hq e]
    have h' := mul_le_mul_of_nonneg_left hl.le (posD' hp).le
    exact_mod_cast (show 5 * (D P : ℚ) ≤ 6 * D Q by linarith only [h,h',posD' hp])

theorem side_bound61 {P Q : Bag} {v : ℕ} (hp : Primes P) (hq : Primes Q)
    (e : mass P * mass Q = 1) (hc : (P ∪ Q).card = 61)
    (hv : v ∈ P) (hb : 1000 ≤ v) :
    (5 * 210^2) * D (P ∪ Q) ≤ 6 * (D ((P ∪ Q).erase v))^2 := by
  obtain ⟨h1,h2⟩ := tail_side61 hp hq e hc hv hb
  have hd := separated hp hq e
  have he : (P ∪ Q).erase v = P.erase v ∪ Q := by
    have hnv := disjoint_left.mp hd hv
    ext p
    simp only [mem_erase,mem_union]
    by_cases h : p = v
    · subst p; simp [hnv]
    · simp [h]
  have hd' : D (P.erase v ∪ Q) = D (P.erase v) * D Q := prod_union (hd.mono_left (erase_subset _ _))
  rw [he,hd',show D (P ∪ Q) = D P * D Q from prod_union hd]
  calc
    _ = 210^2 * D Q * (5 * D P) := by ring
    _ ≤ (D (P.erase v))^2 * D Q * (6 * D Q) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 2)) h2
    _ = _ := by ring

theorem both_sides61 {P Q : Bag} {v : ℕ} (hp : Primes P) (hq : Primes Q)
    (e : mass P * mass Q = 1) (hc : (P ∪ Q).card = 61)
    (hv : v ∈ P ∪ Q) (hb : 1000 ≤ v) :
    (5 * 210^2) * D (P ∪ Q) ≤ 6 * (D ((P ∪ Q).erase v))^2 := by
  rcases mem_union.mp hv with h | h
  · exact side_bound61 hp hq e hc h hb
  · rw [union_comm]
    exact side_bound61 hq hp (by rw [mul_comm,e]) (by rw [union_comm,hc]) h hb


theorem prepare61 {P Q : Bag} (hp : Primes P) (hq : Primes Q)
    (e : mass P * mass Q = 1) (hc : (P ∪ Q).card = 61) :
    ∃ W : Bag, ∃ u v : ℕ, u < v ∧ 0 < u ∧ u ∉ W ∧ v ∉ W ∧
      P ∪ Q = insert u (insert v W) ∧ W.card = 59 ∧ (∀ p ∈ W, p < u) ∧
      5*u ≤ 12 * D W ∧ D W ≤ 10^124 ∧ (10^6 ≤ u → D W ≤ 253 * 10^111) ∧
      (D (P ∪ Q) < 10^183 ∨ (5 * 210^2) * D (P ∪ Q) ≤ 6 * (D W * u)^2) := by
  let U := P ∪ Q
  have ha : Primes U := fun p hm => (mem_union.mp hm).elim (hp p) (hq p)
  have hu : U.card = 61 := hc
  obtain ⟨v,hv,hm⟩ := exists_max_image U (fun x => x) (card_pos.mp (by omega))
  have hc1 : (U.erase v).card = 60 := by rw [card_erase_of_mem hv,hu]
  obtain ⟨u,hu',hm'⟩ := exists_max_image (U.erase v) (fun x => x) (card_pos.mp (by omega))
  let W := (U.erase v).erase u
  have hcw : W.card = 59 := by unfold W; rw [card_erase_of_mem hu',hc1]
  have htu := mem_erase.mp hu'
  have hlt : u < v := lt_of_le_of_ne (hm _ htu.2) htu.1
  have hub := (ha _ htu.2).pos
  have hwn : u ∉ W := notMem_erase _ _
  have hvn : v ∉ W := fun h => notMem_erase _ _ (mem_erase.mp h).2
  have hun : P ∪ Q = insert u (insert v W) := by
    rw [insert_comm]
    unfold W
    rw [insert_erase hu',insert_erase hv]
  obtain ⟨hw,hs,hn⟩ := necessary61 hp hq e hwn hvn hlt.ne hun hcw hub le_rfl hlt.le
  obtain ⟨hd,hd'⟩ := core59_bounds hw hcw (fun p h => hm' p (mem_erase.mp h).2) hs
  have hless : ∀ p ∈ W, p < u := fun p h =>
    lt_of_le_of_ne (hm' p (mem_erase.mp h).2) (mem_erase.mp h).1
  refine ⟨W,u,v,hlt,hub,hwn,hvn,hun,hcw,hless,det_height hw hn,hd,hd',?_⟩
  by_cases hb : 1000 ≤ v
  · right
    have he : D W * u = D (U.erase v) := splitD hu'
    rw [he]
    exact both_sides61 hp hq e hc hv hb
  · left
    have hd0 : D U ≤ 999^U.card := by
      apply prod_le_pow_card
      intro p h
      exact (hm p h).trans (show v ≤ 999 by omega)
    change D U < 10^183
    rw [hu] at hd0
    exact hd0.trans_lt (by decide +kernel)

theorem height61_second {P Q : Bag} (hp : Primes P) (hq : Primes Q)
    (e : mass P * mass Q = 1) (hc : (P ∪ Q).card = 61) :
    ∃ W : Bag, ∃ u v : ℕ, u < v ∧ u ∉ W ∧ v ∉ W ∧
      P ∪ Q = insert u (insert v W) ∧ W.card = 59 ∧ (∀ p ∈ W, p < u) ∧
      u < 10^114 ∧ D (P ∪ Q) < 10^450 := by
  obtain ⟨W,u,v,hlt,_,hu,hv,he,hw,hwlt,hb,hd,hd',ht⟩ := prepare61 hp hq e hc
  have hh : u < 10^114 ∧ D W * u ≤ 154 * 10^225 := by
    by_cases h : 10^6 ≤ u
    · have h1 := hd' h
      have h2 : u ≤ 608 * 10^111 := by omega
      exact ⟨h2.trans_lt (by decide +kernel),(Nat.mul_le_mul h1 h2).trans (by decide +kernel)⟩
    · have h1 := le_of_not_ge h
      exact ⟨h1.trans_lt (by decide +kernel),(Nat.mul_le_mul hd h1).trans (by decide +kernel)⟩
  refine ⟨W,u,v,hlt,hu,hv,he,hw,hwlt,hh.1,?_⟩
  rcases ht with ht | ht
  · exact ht.trans (by decide +kernel)
  · have h := ht.trans (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hh.2 2))
    omega

/-- Fully unconditional and symmetric in the sets; no primality or
    numerical bound beyond what is explicit in the question. -/
theorem height61 (P Q : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (hc : (P ∪ Q).card = 61)
    (e : (∑ p ∈ P, 1 / (p : ℚ)) * (∑ q ∈ Q, 1 / (q : ℚ)) = 1) :
    (∏ p ∈ P ∪ Q, p) < 10^450 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h⟩ := height61_second hp hq e hc
  exact h

/-- Sharper bound given (and only given) the external search premise. -/
theorem height263_of_complete_check
    (checked : ∀ W : Bag, W.card = 59 → Primes W → 2-2/(10^20 : ℚ) ≤ mass W →
      ¬ NearSplit W (10^20))
    (P Q : Bag) (hp : Primes P) (hq : Primes Q) (hc : (P ∪ Q).card = 61)
    (e : mass P * mass Q = 1) : D (P ∪ Q) < 10^263 := by
  obtain ⟨W,u,v,hlt,_,hu,hv,he,hw,_,_,hd,hd',ht⟩ := prepare61 hp hq e hc
  have h20 : u < 10^20 := by
    apply second_bound_of_complete_check (10^20) (by decide) _ hp hq e hu hv hlt he hw
    push_cast
    exact checked
  have hh : D W * u ≤ 253 * 10^131 := by
    by_cases h : 10^6 ≤ u
    · exact (Nat.mul_le_mul (hd' h) h20.le).trans (by decide +kernel)
    · exact (Nat.mul_le_mul hd (le_of_not_ge h)).trans (by decide +kernel)
  rcases ht with ht | ht
  · exact ht.trans (by decide +kernel)
  · have h := ht.trans (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hh 2))
    omega

/-- A second, wider and independently enumerated window. -/
theorem height259_of_complete_check
    (checked : ∀ W : Bag, W.card = 59 → Primes W → 2-2/(10^18 : ℚ) ≤ mass W →
      ¬ NearSplit W (10^18))
    (P Q : Bag) (hp : Primes P) (hq : Primes Q) (hc : (P ∪ Q).card = 61)
    (e : mass P * mass Q = 1) : D (P ∪ Q) < 10^259 := by
  obtain ⟨W,u,v,hlt,_,hu,hv,he,hw,_,_,hd,hd',ht⟩ := prepare61 hp hq e hc
  have h18 : u < 10^18 := by
    apply second_bound_of_complete_check (10^18) (by decide) _ hp hq e hu hv hlt he hw
    push_cast
    exact checked
  have hh : D W * u ≤ 253 * 10^129 := by
    by_cases h : 10^6 ≤ u
    · exact (Nat.mul_le_mul (hd' h) h18.le).trans (by decide +kernel)
    · exact (Nat.mul_le_mul hd (le_of_not_ge h)).trans (by decide +kernel)
  rcases ht with ht | ht
  · exact ht.trans (by decide +kernel)
  · have h := ht.trans (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hh 2))
    omega

end E307

#print axioms E307.height61
#print axioms E307.height263_of_complete_check

#print axioms E307.height259_of_complete_check
