import Tables
import Mathlib.Algebra.Order.Ring.Pow

/-! A cardinality-preserving comparison. The sharp form below is equivalent
    to S(W) ≤ S(first 58) + D(first 58)/D(W) when |W|=59. -/
namespace E307
open Finset
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1600000

theorem spend {A : Bag} {f c : ℕ → ℚ} {n : ℕ}
    (hf : ∀ p ∈ A, 0 ≤ f p) (hc : ∀ p ∈ A, 0 ≤ c p)
    (h : ∀ p ∈ A, c p ≤ 1 → f p * (1 - c p)^n ≤ 1) (hcap : ∑ p ∈ A, c p ≤ 1) :
    (∏ p ∈ A, f p) * (1 - ∑ p ∈ A, c p)^n ≤ 1 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hp' : p ∈ insert p S := mem_insert_self _ _
    have hc' : ∀ q ∈ S, 0 ≤ c q := fun q hq => hc q (mem_insert_of_mem hq)
    have hf' : ∀ q ∈ S, 0 ≤ f q := fun q hq => hf q (mem_insert_of_mem hq)
    rw [sum_insert hp] at hcap
    have ha := hc p hp'
    have hb : 0 ≤ ∑ q ∈ S, c q := sum_nonneg hc'
    have hS := ih hf' hc' (fun q hq => h q (mem_insert_of_mem hq)) (by linarith)
    have h0 : 0 ≤ (∏ q ∈ S, f q) := prod_nonneg hf'
    have h1 : 1 - (c p + ∑ q ∈ S, c q) ≤ (1 - c p)*(1 - ∑ q ∈ S, c q) := by
      linarith only [mul_nonneg ha hb]
    rw [prod_insert hp, sum_insert hp]
    calc
      _ ≤ f p * (∏ q ∈ S, f q) * ((1-c p)*(1-∑ q ∈ S, c q))^n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h1 n) (mul_nonneg (hf p hp') h0)
      _ = (f p*(1-c p)^n) * ((∏ q ∈ S, f q)*(1-∑ q ∈ S, c q)^n) := by rw [mul_pow]; ring
      _ ≤ 1 := mul_le_one₀ (h p hp' (by linarith)) (mul_nonneg h0 (pow_nonneg (by linarith) n)) hS

theorem combine_cost {a b h k : ℚ} {n : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (h0 : h+k ≤ 1) (h1 : a*(1-h)^n ≤ 1) (h2 : b*(1-k)^n ≤ 1) :
    a*b*(1-(h+k))^n ≤ 1 := by
  have ht : 1-(h+k) ≤ (1-h)*(1-k) := by linarith only [mul_nonneg hh hk]
  calc
    _ ≤ a*b*((1-h)*(1-k))^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) ht n) (mul_nonneg ha hb)
    _ = (a*(1-h)^n)*(b*(1-k)^n) := by rw [mul_pow]; ring
    _ ≤ 1 := mul_le_one₀ h1 (mul_nonneg hb (pow_nonneg (by linarith) n)) h2

theorem weight59 {W : Bag} (hw : Primes W) (hc : W.card = 59)
    {r : ℚ} (hr : 0 ≤ r) {n : ℕ} (hcap : r*(mass L59 - mass W) ≤ 1)
    (hmiss : ∀ p ∈ L59 \ W, r*(1/(p : ℚ)-1/277) ≤ 1 → (277/(p : ℚ))*(1-r*(1/(p : ℚ)-1/277))^n ≤ 1)
    (hextra : ∀ q ∈ W \ L59, r*(1/277-1/(q : ℚ)) ≤ 1 → ((q : ℚ)/277)*(1-r*(1/277-1/(q : ℚ)))^n ≤ 1) :
    (D W : ℚ) * (1-r*(mass L59 - mass W))^n ≤ D L59 := by
  let H := L59 \ W
  let X := W \ L59
  let a (p : ℕ) := (277 : ℚ) / p
  let b (q : ℕ) := (q : ℚ) / 277
  let ch (p : ℕ) := r*(1/(p : ℚ)-1/277)
  let cx (q : ℕ) := r*(1/277-1/(q : ℚ))
  have hh : ∀ p ∈ H, 0 ≤ ch p := by
    intro p hp
    obtain ⟨hp0,hp1⟩ := fits (lo := 2) (hi := 278) (mem_sdiff.mp hp).1
    apply mul_nonneg hr
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by exact_mod_cast (show 0 < p by omega))
      (by exact_mod_cast (show p ≤ 277 by omega)))
  have hx : ∀ q ∈ X, 0 ≤ cx q := by
    intro q hq
    obtain ⟨hq0,hq1⟩ := mem_sdiff.mp hq
    have h : 278 ≤ q := le_of_not_gt (fun h => hq1 (covers (hw q hq0) (hw q hq0).two_le h))
    exact mul_nonneg hr (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (show 277 ≤ q by omega))))
  have hea : H.card = X.card := by
    have h1 := card_sdiff_add_card_inter L59 W
    have h2 := card_sdiff_add_card_inter W L59
    rw [inter_comm, facts59.1] at h1
    rw [hc] at h2
    exact Nat.add_right_cancel (h1.trans h2.symm)
  have he : (∑ p ∈ H, ch p) + (∑ q ∈ X, cx q) = r*(mass L59-mass W) := by
    unfold ch cx
    rw [← mul_sum,← mul_sum,sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,hea]
    have h1 : mass H + mass (W ∩ L59) = mass L59 := by
      rw [inter_comm]
      exact partsMass L59 W
    have h2 : mass X + mass (W ∩ L59) = mass W := partsMass W L59
    unfold mass at *
    rw [← h1,← h2]
    ring
  have hs := he.trans_le hcap
  have hsa := sum_nonneg hh
  have hsb := sum_nonneg hx
  have ha : ∀ p ∈ H, 0 ≤ a p := by intro p _; unfold a; positivity
  have hb : ∀ p ∈ X, 0 ≤ b p := by intro p _; unfold b; positivity
  have hh' := spend (n := n) ha hh hmiss (by linarith)
  have hx' := spend (n := n) hb hx hextra (by linarith)
  have h := combine_cost (prod_nonneg ha) (prod_nonneg hb) hsa hsb hs hh' hx'
  rw [he] at h
  have ec : (∏ p ∈ H, a p) * (∏ q ∈ X, b q) * (D L59 : ℚ) = D W := by
    have h1 : D H * D (W ∩ L59) = D L59 := by
      rw [inter_comm]
      exact partsD L59 W
    have h2 : D X * D (W ∩ L59) = D W := partsD W L59
    have hD : (0 : ℚ) < D H := by
      exact_mod_cast (show 0 < D H from prod_pos (fun p hp =>
        lt_of_lt_of_le (by decide : 0 < 2) (fits (lo := 2) (hi := 278) (mem_sdiff.mp hp).1).1))
    have ea : (∏ p ∈ H, a p) = 277^H.card / (D H : ℚ) := by
      simp only [a, prod_div_distrib, prod_const,D,Nat.cast_prod]
    have eb : (∏ q ∈ X, b q) = (D X : ℚ) / 277^X.card := by
      simp only [b, prod_div_distrib, prod_const,D,Nat.cast_prod]
    rw [ea,eb,hea,← h1,← h2,Nat.cast_mul,Nat.cast_mul]
    field_simp
  have hh0 := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℚ) (D L59))
  rw [one_mul, mul_right_comm _ _ (D L59 : ℚ), ec] at hh0
  exact hh0

theorem sharp59 {W : Bag} (hw : Primes W) (hc : W.card = 59)
    (hm : 277*(mass L59 - mass W) ≤ 1) :
    (D W : ℚ)*(1-277*(mass L59 - mass W)) ≤ D L59 := by
  rw [← pow_one (1-277*(mass L59 - mass W))]
  apply weight59 hw hc (by norm_num) hm
  · intro p hp _
    have h : (0 : ℚ) < p := by
      exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (fits (lo := 2) (hi := 278) (mem_sdiff.mp hp).1).1)
    rw [pow_one]
    field_simp
    linarith only [sq_nonneg ((p : ℚ)-277)]
  · intro q hq _
    have h : (0 : ℚ) < q := by exact_mod_cast (hw q (mem_sdiff.mp hq).1).pos
    rw [pow_one]
    field_simp
    linarith


theorem spend64 {f c : ℚ} (hc : 0 ≤ c) (hc' : c ≤ 1) (hf : f ≤ 1 + 64*c) :
    f*(1-c)^64 ≤ 1 := by
  have hh : f ≤ (1+c)^64 := by
    have h := one_add_mul_le_pow (show -2 ≤ c by linarith) 64
    norm_num only [Nat.cast_ofNat] at h
    exact hf.trans h
  calc
    _ ≤ (1+c)^64*(1-c)^64 := mul_le_mul_of_nonneg_right hh (pow_nonneg (by linarith) _)
    _ = ((1+c)*(1-c))^64 := (mul_pow _ _ _).symm
    _ ≤ 1 := pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by linarith [sq_nonneg c])

theorem small59 {W : Bag} (hw : Primes W) (hc : W.card = 59)
    (hmax : ∀ p ∈ W, p ≤ 2000) (hs : 2-2/277 ≤ mass W) : D W ≤ 10^124 := by
  have h0 : 11/16 ≤ 1 - (2000/64)*(mass L59 - mass W) := by linarith only [hs,facts59.2.2]
  have h := weight59 hw hc (r := 2000/64) (n := 64) (by norm_num) (by linarith) (by
    intro p hp hin
    obtain ⟨hp0,hp1⟩ := fits (lo := 2) (hi := 278) (mem_sdiff.mp hp).1
    have hpos : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
    have hb : (p : ℚ) ≤ 277 := by exact_mod_cast (show p ≤ 277 by omega)
    apply spend64 (mul_nonneg (by norm_num)
      (sub_nonneg.mpr (one_div_le_one_div_of_le hpos hb))) hin
    field_simp
    linarith) (by
    intro q hq hin
    obtain ⟨hq0,hq1⟩ := mem_sdiff.mp hq
    have ht : 278 ≤ q := le_of_not_gt (fun h => hq1 (covers (hw q hq0) (hw q hq0).two_le h))
    have hpos : (0 : ℚ) < q := by exact_mod_cast (hw q hq0).pos
    have hl : 277 ≤ (q : ℚ) := by exact_mod_cast (show 277 ≤ q by omega)
    have hu : (q : ℚ) ≤ 2000 := by exact_mod_cast hmax q hq0
    apply spend64 (mul_nonneg (by norm_num)
      (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hl))) hin
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)])
  have h' := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h0 64) (posD' hw).le).trans h
  have hd : (D L59 : ℚ) < 878*10^110 := by exact_mod_cast facts59.2.1
  exact_mod_cast (show (D W : ℚ) ≤ 10^124 by linarith only [h',hd])

theorem core59_bounds {W : Bag} {u : ℕ} (hw : Primes W) (hc : W.card = 59)
    (hmax : ∀ p ∈ W, p ≤ u) (hs : 2-2/(u : ℚ) ≤ mass W) :
    D W ≤ 10^124 ∧ (10^6 ≤ u → D W ≤ 253 * 10^111) := by
  rw [show (2 : ℚ)/u = 2*(1/(u : ℚ)) by ring] at hs
  have hd : (D L59 : ℚ) < 878*10^110 := by exact_mod_cast facts59.2.1
  constructor
  · by_cases hu : u < 277
    · have hsub : W ⊆ L59 := fun p hp => covers (hw p hp) (hw p hp).two_le
        (show p < 278 from (hmax p hp).trans_lt (by omega))
      have he : W = L59 := eq_of_subset_of_card_le hsub (by rw [hc, facts59.1])
      rw [he]
      exact facts59.2.1.le.trans (by decide +kernel)
    by_cases ht : u ≤ 2000
    · have h : 1/(u : ℚ) ≤ 1/277 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 277 ≤ u by omega))
      exact small59 hw hc (fun p hp => (hmax p hp).trans ht) (by linarith only [h,hs])
    have h : 1/(u : ℚ) ≤ 1/2000 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 2000 ≤ u by omega))
    have h0 : 1/20 ≤ 1-277*(mass L59 - mass W) := by linarith only [h,hs,facts59.2.2]
    have h1 := (mul_le_mul_of_nonneg_left h0 (posD' hw).le).trans (sharp59 hw hc (by linarith))
    exact_mod_cast (show (D W : ℚ) ≤ 10^124 by linarith only [h1,hd])
  · intro hu
    have h : 1/(u : ℚ) ≤ 1/10^6 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hu)
    have h0 : 348/1000 ≤ 1-277*(mass L59 - mass W) := by linarith only [h,hs,facts59.2.2]
    have h1 := (mul_le_mul_of_nonneg_left h0 (posD' hw).le).trans (sharp59 hw hc (by linarith))
    exact_mod_cast (show (D W : ℚ) ≤ 253*10^111 by linarith only [h1,hd])

end E307
