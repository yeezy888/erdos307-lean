import Refine

/-! If the size is 211 or 212 and one side has three primes, the other side
    would have two enormous primes and leave an extremal 206-set. The latter
    conclusion is unconditional. Only the last corollary requests a gap. -/
namespace E307
open Finset
set_option exponentiation.threshold 4096
set_option maxHeartbeats 2000000

def Rare206 (W : Bag) : Prop :=
  Primes W ∧ (∀ p ∈ W, 7 ≤ p) ∧ W.card = 206 ∧
  0 < 6/5 - mass W ∧ 6/5 - mass W < 1/10^23

theorem eliminate_small {Q : Bag} (hq : Primes Q) (hl : ∀ q ∈ Q, 7 ≤ q)
    (hc : Q.card ≤ 208) (hs : 119999/100000 ≤ mass Q)
    (he : (6 - 5 * mass Q) * (D Q : ℚ) = 36) (hsmall : ∀ p ∈ Q, p ≤ 10^6) : False := by
  obtain ⟨hh,ht⟩ := small_max_prod hq hl hc hs hsmall
  let t := D (M \ Q) * D (Q \ M)
  have ht0 : 0 < t := Nat.mul_pos
    (prod_pos (fun p hp => posM p (mem_sdiff.mp hp).1))
    (prod_pos (fun p hp => (hq p (mem_sdiff.mp hp).1).pos))
  have hc' : Clears (mass M) (mass Q) t := clear_sdiff posM (fun p hp => (hq p hp).pos)
  have hq' : 0 < 6 - 5 * mass Q :=
    pos_of_mul_pos_left (by rw [he]; norm_num) (posD' hq).le
  have hg := barrier more205.2.2 hc' ht0
    ((Nat.mul_le_mul_left 2 ht).trans (by decide +kernel)) hq'
  have hb : D Q ≤ 72 * 10^300 * t := by
    have h := mul_le_mul_of_nonneg_right hg (posD' hq).le
    rw [one_mul, mul_assoc (2 * ((10^300 : ℕ) : ℚ) * t), he] at h
    have h' : (D Q : ℚ) ≤ 72 * ((10^300 : ℕ) : ℚ) * (t : ℚ) := by linarith only [h]
    exact_mod_cast h'
  have hfin : D M ≤ 72 * 10^300 * (10^94)^2 := by
    apply Nat.le_of_mul_le_mul_right _ ht0
    have hbal : D M * t = D Q * D (M \ Q)^2 := prod_balance M Q
    rw [hbal]
    calc
      _ ≤ (72 * 10^300 * t) * (10^94)^2 := Nat.mul_le_mul hb (Nat.pow_le_pow_left hh 2)
      _ = _ := by ring
  exact (by decide +kernel : ¬(10^535 : ℕ) ≤ 72 * 10^300 * (10^94)^2) (pool205.2.1.trans hfin)

theorem huge_pair {P Q : Bag} (hp : Primes P) (hq : Primes Q) (h3 : P.card = 3)
    (e : mass P * mass Q = 1) (hc : (P ∪ Q).card ≤ 212) :
    Q.card = 208 ∧ ∃ z ∈ Q, ∃ y ∈ Q.erase z,
      10^24 < y ∧ y ≤ z ∧ Rare206 ((Q.erase z).erase y) := by
  obtain ⟨hpar,hl,hs,he⟩ := shapeQ hp hq h3 e hc
  have hn := three_force_211 P Q hp hq h3 e
  rw [card_union_of_disjoint (separated hp hq e)] at hn hc
  have h208 : Q.card = 208 := by omega
  refine ⟨h208,?_⟩
  obtain ⟨z,hz,hmax⟩ := exists_max_image Q (fun p => p) (card_pos.mp (by omega))
  have hz0 : 10^6 < z := by
    by_contra! hh
    exact eliminate_small hq hl h208.le hs he (fun p h => (hmax p h).trans hh)
  have hD : (10 : ℚ)^50 ≤ D Q := by
    have h0 : 2^208 ≤ D Q := h208 ▸ (Q.pow_card_le_prod (fun p => p) 2
      (fun p h => (hq p h).two_le))
    exact_mod_cast (show (10 : ℕ)^50 ≤ D Q from le_trans (by decide +kernel) h0)
  have hv : 0 < 6 - 5 * mass Q := pos_of_mul_pos_left (by rw [he]; norm_num) (posD' hq).le
  have hg : 6 - 5 * mass Q ≤ 36 / 10^50 := by
    have := mul_le_mul_of_nonneg_left hD hv.le
    apply (le_div_iff₀ (by norm_num : (0 : ℚ) < 10^50)).mpr
    exact this.trans_eq he
  let W := Q.erase z
  have hw : Primes W := hq.sub (erase_subset z Q)
  have hwc : W.card = 207 := by unfold W; rw [card_erase_of_mem hz, h208]
  have em : mass W + 1/(z : ℚ) = mass Q := splitMass hz
  have hw' : 119999/100000 ≤ mass W := by
    have h1 : 1/(z : ℚ) ≤ 1/10^6 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hz0.le)
    linarith only [em, hg, h1]
  have hlarge : ∃ y ∈ W, 10^24 < y := by
    by_contra! h
    obtain ⟨hH,hT⟩ := large_max_prod hw (fun p h' => hl p (mem_erase.mp h').2) hwc hw' h
    exact double_barrier hq he hz (Z := 10^269) hH hT more205.1 more205.2.1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨y,hy,hy'⟩ := hlarge
  have hyz : y ≤ z := hmax _ (mem_erase.mp hy).2
  have h1 : 1/(y : ℚ) ≤ 1/10^24 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hy'.le)
  have h2 : 1/(z : ℚ) ≤ 1/10^24 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hy'.le.trans hyz)
  refine ⟨z,hz,y,hy,hy',hyz,hw.sub (erase_subset y W),?_,?_,?_,?_⟩
  · exact fun p h' => hl p (mem_erase.mp (mem_erase.mp h').2).2
  · rw [card_erase_of_mem hy,hwc]
  · have ep := splitMass hy
    have hy0 : (0 : ℚ) < y := by exact_mod_cast (hw y hy).pos
    have hz' : (0 : ℚ) < z := by exact_mod_cast (hq z hz).pos
    change 0 < 6/5 - mass (W.erase y)
    linarith only [hv,ep,em,one_div_pos.mpr hy0,one_div_pos.mpr hz']
  · change 6/5 - mass (W.erase y) < 1/10^23
    linarith only [splitMass hy,em,hg,h1,h2]

/-- The C++ search checks precisely the remaining hypothesis.
    It is intentionally NOT assumed anywhere in the unconditional proofs. -/
theorem bound213_of_gap (gap : ∀ W : Bag, ¬ Rare206 W)
    (P Q : Bag) (hp : Primes P) (hq : Primes Q) (h3 : P.card = 3 ∨ Q.card = 3)
    (e : mass P * mass Q = 1) : 213 ≤ (P ∪ Q).card := by
  by_contra! h
  rcases h3 with h3|h3
  · obtain ⟨_,_,_,_,_,_,_,hr⟩ := huge_pair hp hq h3 e (by omega)
    exact gap _ hr
  · rw [union_comm] at h
    obtain ⟨_,_,_,_,_,_,_,hr⟩ := huge_pair hq hp h3 (by rw [mul_comm,e]) (by omega)
    exact gap _ hr

end E307
#print axioms E307.huge_pair
#print axioms E307.bound213_of_gap
