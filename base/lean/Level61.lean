import Reductions
import FourShape

/-! A certificate interface for the projected search. This proves a necessary
    condition and its interval filter. There is no axiom asserting that the
    C++ enumeration is complete. -/
namespace E307
open Finset
set_option maxHeartbeats 1400000

def NearSplit (W : Bag) (B : ℕ) : Prop :=
  ∃ G H : Bag, G ∪ H = W ∧ Disjoint G H ∧ mass G ≤ mass H ∧
    0 < 1 - mass G * mass H ∧ (1 - mass G * mass H) * B ≤ 12/5 ∧ ArithmeticTest G H

theorem mass_mono {X Y : Bag} (h : X ⊆ Y) : mass X ≤ mass Y := by
  apply Finset.sum_le_sum_of_subset_of_nonneg h
  intros
  positivity

theorem mass_two {P Q : Bag} (e : mass P * mass Q = 1) : 2 ≤ mass P + mass Q := by
  by_contra! hh
  have hp := mass_nonneg P
  have hq := mass_nonneg Q
  have ht : 0 < (2 - (mass P + mass Q)) * (2 + (mass P + mass Q)) :=
    mul_pos (by linarith) (by linarith)
  linarith only [sq_nonneg (mass P - mass Q), ht, e]

theorem removal_gap {x y X Y t s b : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ X)
    (hy' : y ≤ Y) (hxy : X*Y = 1) (hu : X+Y ≤ 20259/10000)
    (hm : x+y+(t+s) = X+Y) (ht : 0 < t) (hs : 0 < s)
    (hb : 0 < b) (htb : t ≤ 1/b) (hsb : s ≤ 1/b) :
    0 < 1-x*y ∧ (1-x*y)*b ≤ 12/5 := by
  constructor
  · have hposX : 0 < X := by
      have hn := hx.trans hx'
      exact lt_of_le_of_ne hn (by intro h; rw [← h] at hxy; norm_num at hxy)
    have hposY : 0 < Y := by
      have hn := hy.trans hy'
      exact lt_of_le_of_ne hn (by intro h; rw [← h] at hxy; norm_num at hxy)
    rcases lt_or_eq_of_le hx' with h|h
    · have a := mul_lt_mul_of_pos_right h hposY
      have c := mul_le_mul_of_nonneg_left hy' hx
      linarith only [a,c,hxy]
    · have h' : y < Y := by linarith only [h,hm,ht,hs]
      have a := mul_lt_mul_of_pos_left h' hposX
      rw [h]
      linarith only [a,hxy]
  · have hxl := reciprocal_gap (u := 84/100) hxy (hx.trans hx') hu (by norm_num) (by norm_num)
    have hyl := reciprocal_gap (u := 84/100) (x := Y) (y := X) (by rw [mul_comm,hxy]) (hy.trans hy')
      (show Y + X ≤ 20259/10000 by rwa [add_comm]) (by norm_num) (by norm_num)
    have v : X*Y-x*y ≤ (6/5)*(t+s) := by
      have a := mul_le_mul_of_nonneg_right (show Y ≤ 6/5 by linarith) (sub_nonneg.mpr hx')
      have c := mul_le_mul_of_nonneg_right (show x ≤ 6/5 by linarith) (sub_nonneg.mpr hy')
      linarith only [a,c,hm]
    have e1 := (le_div_iff₀ hb).mp htb
    have e2 := (le_div_iff₀ hb).mp hsb
    rw [hxy] at v
    linarith only [mul_le_mul_of_nonneg_right v hb.le,e1,e2]

/-- In any solution, after deleting any two primes at least B, the remaining
    59-set occurs in the enumerator, with a split passing the divisibility tests. -/
theorem necessary61 {P Q W : Bag} {u v B : ℕ} (hp : Primes P) (hq : Primes Q)
    (e : mass P * mass Q = 1) (hu : u ∉ W) (hv : v ∉ W) (hne : u ≠ v)
    (h : P ∪ Q = insert u (insert v W)) (hc : W.card = 59)
    (hb : 0 < B) (hbu : B ≤ u) (hbv : B ≤ v) :
    Primes W ∧ 2 - 2 / (B : ℚ) ≤ mass W ∧ NearSplit W B := by
  let G := P ∩ W
  let H := Q ∩ W
  have hd := separated hp hq e
  have hsub : W ⊆ P ∪ Q := by rw [h]; exact (subset_insert _ _).trans (subset_insert _ _)
  have hw : G ∪ H = W := by
    ext p
    simp only [G,H,mem_union,mem_inter]
    constructor
    · tauto
    · intro hh
      have := mem_union.mp (hsub hh)
      tauto
  have hd' : Disjoint G H := hd.mono inter_subset_left inter_subset_left
  have hh : Primes (P ∪ Q) := fun p hm => (mem_union.mp hm).elim (hp p) (hq p)
  have hU : (P ∪ Q).card ≤ 66 := by
    rw [h]
    have h1 := card_insert_le u (insert v W)
    have h2 := card_insert_le v W
    omega
  have hsum : mass P + mass Q < 20259/10000 := by
    have h1 := small66 hh hU
    exact (show mass (P ∪ Q) = mass P + mass Q from sum_union hd) ▸ h1
  have he : mass W + (1/(u : ℚ) + 1/(v : ℚ)) = mass P + mass Q := by
    have ht : mass (P ∪ Q) = mass P + mass Q := sum_union hd
    rw [h] at ht
    have hu' : u ∉ insert v W := by simp [hne,hu]
    unfold mass at ht ⊢
    rw [sum_insert hu',sum_insert hv] at ht
    linarith only [ht]
  have hb' : (0 : ℚ) < B := by exact_mod_cast hb
  have hub : (B : ℚ) ≤ u := by exact_mod_cast hbu
  have hvb : (B : ℚ) ≤ v := by exact_mod_cast hbv
  have hu1 := one_div_le_one_div_of_le hb' hub
  have hv1 := one_div_le_one_div_of_le hb' hvb
  refine ⟨hh.sub hsub, ?_, ?_⟩
  · rw [show (2 : ℚ)/B = 1/(B : ℚ) + 1/(B : ℚ) by ring]
    linarith only [mass_two e, he, hu1, hv1]
  have hmass : mass G + mass H = mass W := by
    calc
      _ = mass (G ∪ H) := (Finset.sum_union hd').symm
      _ = _ := by rw [hw]
  rw [← hmass] at he
  obtain ⟨h1,h2⟩ := removal_gap (mass_nonneg G) (mass_nonneg H)
    (mass_mono inter_subset_left) (mass_mono inter_subset_left) e hsum.le he
    (one_div_pos.mpr (hb'.trans_le hub)) (one_div_pos.mpr (hb'.trans_le hvb)) hb' hu1 hv1
  have har : ArithmeticTest G H := test_two hp hq e hu hv h
  rcases le_total (mass G) (mass H) with hl|hl
  · exact ⟨G,H,hw,hd',hl,h1,h2,har⟩
  · rw [mul_comm (mass G)] at h1 h2
    exact ⟨H,G,(union_comm H G).trans hw,hd'.symm,hl,h1,h2,har.flip⟩

/-- A rational bracketing rule: no square root needs to be trusted. -/
theorem bracket {x y lo hi b : ℚ} (hxy : x ≤ y) (hb : 0 < b)
    (h1 : 0 < 1-x*y) (h2 : (1-x*y)*b ≤ 12/5)
    (hl : 12/5 < (1-lo*(x+y-lo))*b) (hu : 1-hi*(x+y-hi) ≤ 0)
    (hord : lo ≤ hi) (hm : 2*hi ≤ x+y) : lo < x ∧ x < hi := by
  constructor
  · by_contra! h
    have hh := mul_nonneg (show 0 ≤ lo-x by linarith) (show 0 ≤ y-lo by linarith)
    have he : 1-lo*(x+y-lo) ≤ 1-x*y := by linarith only [hh]
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right he hb.le).trans h2)) hl
  · by_contra! h
    have hh := mul_nonneg (show 0 ≤ x-hi by linarith) (show 0 ≤ y-hi by linarith)
    linarith only [hh,h1,hu]

/-- Explicitly conditional consumer of the external finite computation. -/
theorem second_bound_of_complete_check (B : ℕ) (hb : 0 < B)
    (checked : ∀ W : Bag, W.card = 59 → Primes W → 2-2/(B : ℚ) ≤ mass W → ¬ NearSplit W B)
    {P Q W : Bag} {u v : ℕ} (hp : Primes P) (hq : Primes Q) (e : mass P * mass Q = 1)
    (hu : u ∉ W) (hv : v ∉ W) (hlt : u < v)
    (h : P ∪ Q = insert u (insert v W)) (hc : W.card = 59) : u < B := by
  by_contra! hbu
  obtain ⟨hp',hm,hs⟩ := necessary61 hp hq e hu hv hlt.ne h hc hb hbu (hbu.trans hlt.le)
  exact checked W hc hp' hm hs

end E307

#print axioms E307.necessary61
#print axioms E307.bracket
#print axioms E307.second_bound_of_complete_check
