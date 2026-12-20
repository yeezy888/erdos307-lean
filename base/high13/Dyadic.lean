import Split13

/-! A rational majorant for products of eight entries, via AM-GM. -/
namespace E307.Level13
open Finset
set_option maxHeartbeats 4500000
set_option exponentiation.threshold 4096


set_option maxRecDepth 4096

theorem dyadic (w : ℕ → ℚ) (hw : ∀ p, 0 ≤ w p) (k : ℕ) (S : Bag) (hc : S.card = 2^k) :
    ∏ p ∈ S, w p ≤ ((∑ p ∈ S, w p)/(2:ℚ)^k)^(2^k:ℕ) := by
  induction k generalizing S with
  | zero =>
    rw [pow_zero] at hc
    obtain ⟨x,rfl⟩ := card_eq_one.mp hc
    simp
  | succ k ih =>
    have hc' := hc
    rw [pow_succ] at hc'
    obtain ⟨T,hs,ht⟩ := exists_subset_card_eq (show 2^k ≤ S.card by omega)
    have hv : (S \ T).card = 2^k := by rw [card_sdiff_of_subset hs]; omega
    have hu := ih T ht
    have hz := ih _ hv
    rw [← prod_sdiff hs, ← sum_sdiff hs]
    refine le_trans (mul_le_mul hz hu (prod_nonneg fun i _ => hw i)
      ((prod_nonneg fun i _ => hw i).trans hz)) ?_
    rw [← mul_pow,show (2:ℕ)^(k+1) = 2*2^k by ring,pow_mul]
    apply pow_le_pow_left₀
    · have ha : 0 ≤ ∑ i ∈ S \ T, w i := sum_nonneg fun i _ => hw i
      have hb : 0 ≤ ∑ i ∈ T, w i := sum_nonneg fun i _ => hw i
      positivity
    · rw [pow_succ (2:ℚ) k]
      have step (a b c : ℚ) (hc : 0 < c) : a/c * (b/c) ≤ ((a+b)/(c*2))^2 := by
        rw [show (a+b)/(c*2) = (a/c+b/c)/2 by field_simp]
        nlinarith only [sq_nonneg (a/c-b/c)]
      exact step _ _ _ (by positivity)

def penalty (p : ℕ) : ℚ := if 241 ≤ p then 1/241 - 1/(p:ℚ) else 0
def weight (p : ℕ) : ℚ := 1 + 279/5 * penalty p
theorem weight_pos (p : ℕ) : 0 ≤ weight p := by
  unfold weight penalty
  split
  · next h =>
    have h' := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<241) (by exact_mod_cast h : (241:ℚ) ≤ p)
    linarith
  · norm_num

def checkPoint (p : ℕ) : Bool :=
  decide (p*(1205*p)^8 ≤ 241*(1205*p+279*(p-241))^8)
theorem checked : ((List.range 797).all checkPoint) = true := by decide +kernel

theorem point {p : ℕ} (hp : p < 797) : (p:ℚ) ≤ 241 * weight p ^ 8 := by
  unfold weight penalty
  split
  · next hi =>
    have hc := List.all_eq_true.mp checked p (List.mem_range.mpr hp)
    unfold checkPoint at hc
    have v : (p:ℚ)*(1205*p)^8 ≤ 241*(1205*p+279*(p-241))^8 := by
      have h0 := of_decide_eq_true hc
      have h1 := Nat.cast_le (α:=ℚ) |>.mpr h0
      push_cast [Nat.cast_sub hi] at h1
      exact h1
    have hp' : 0 < (p:ℚ) := by exact_mod_cast (show 0<p by omega)
    have he : 1 + (279:ℚ) / 5 * (1 / 241 - 1 / (p:ℚ)) =
        (1205*p+279*(p-241))/(1205*p) := by field_simp; ring
    rw [he, div_pow,← mul_div_assoc]
    exact (le_div_iff₀ (by positivity)).mpr v
  · next hi => norm_num; exact_mod_cast (show p ≤ 241 by omega)

end E307.Level13

