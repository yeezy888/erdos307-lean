import PairTags

open Finset
namespace E307.Shift
variable {A B S T : Bag} {a b d p n m K J u c : ℕ} {w : ℕ → ℕ}
variable {z : ℤ} {X L H : ℕ}

variable {F : Finset (Bag × Bag)} {x y : Bag × Bag} {r s V : ℕ}


theorem harmonic_aux (t k v : ℕ) (hv : v < 2^k) :
    (∑ i ∈ range v, t/(i+1)) ≤ k*t := by
  induction k generalizing v with
  | zero =>
    rw [pow_zero] at hv
    simp [show v = 0 by omega]
  | succ k ih =>
    have hk : 0 < 2^k := by positivity
    rw [pow_succ] at hv
    have h₁ := ih (2^k-1) (by omega)
    have h₂ : (∑ i ∈ range (2^k), t/(2^k-1+i+1)) ≤ t := by
      refine le_trans (sum_le_sum (g := fun _ => t/2^k)
        (fun i _ => Nat.div_le_div_left (by omega) hk)) ?_
      rw [sum_const,card_range,smul_eq_mul]
      exact Nat.mul_div_le _ _
    have he : v ≤ 2^k-1+2^k := by omega
    refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono he)
      (fun _ _ _ => Nat.zero_le _)) ?_
    rw [sum_range_add,Nat.succ_mul]
    exact Nat.add_le_add h₁ h₂

theorem harmonic (t v : ℕ) :
    (∑ i ∈ range v, t/(i+1)) ≤ (Nat.log 2 v + 1)*t :=
  harmonic_aux t _ _ (Nat.lt_pow_succ_log_self (by decide) v)

theorem row_sum {f : ℕ → ℕ} (hr : 0 < r) (hu : 0 < u)
    (ha : ∀ i, r*(i+1) ≤ u → f i ≤ 1)
    (hb : ∀ i, f i ≤ X/(r*(i+1))^2+1) :
    (∑ i ∈ range (V/r), f i) ≤ V/r+(2*X/u)/r := by
  let g (i : ℕ) := (2*X/r^2) / max (u/r+1) (i+1)
  have step : ∀ i < V/r, f i + g (i+1) ≤ 1 + g i := by
    intro i _
    unfold g
    rcases lt_or_ge i (u/r) with h | h
    · have he := ha i (by rw [mul_comm];exact (Nat.le_div_iff_mul_le hr).mp h)
      rw [max_eq_left (Nat.succ_le_succ h),max_eq_left (by omega : i+1 ≤ u/r+1)]
      exact Nat.add_le_add_right he _
    · rw [max_eq_right (by omega : u/r+1 ≤ i+1+1),max_eq_right (Nat.succ_le_succ h)]
      have hh' := hb i
      rw [mul_pow,← Nat.div_div_eq_div_mul] at hh'
      have h₁ : 2*(X/r^2) ≤ 2*X/r^2 := by
        apply (Nat.le_div_iff_mul_le (by positivity : 0 < r^2)).mpr
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      have h₄ : X/r^2/(i+1)^2 + (2*X/r^2)/(i+1+1) ≤ (2*X/r^2)/(i+1) := by
        let t := 2*X/r^2
        have h₀ : (X/r^2/(i+1)^2) * ((i+1)*(i+1+1)) ≤ t := by
          calc
            _ ≤ X/r^2/(i+1)^2 * (2*(i+1)^2) := Nat.mul_le_mul_left _ (by nlinarith)
            _ = 2 * (X/r^2/(i+1)^2 * (i+1)^2) := by ring
            _ ≤ t := le_trans (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)) h₁
        apply (Nat.le_div_iff_mul_le (show 0 < i+1 by omega)).mpr
        apply Nat.le_of_mul_le_mul_right _ (show 0 < i+1+1 by omega)
        change (_ + t / (i + 1 + 1)) * (i+1) * (i+1+1) ≤ t * (i+1+1)
        nlinarith only [h₀,Nat.mul_le_mul_right (i+1) (Nat.div_mul_le_self t (i+1+1))]
      exact le_trans (Nat.add_le_add_right hh' _)
        (by rw [add_comm _ 1,add_assoc];exact Nat.add_le_add_left h₄ _)
  have h₀ : g 0 ≤ 2*X/u/r := by
    unfold g
    rw [max_eq_left (Nat.succ_le_succ (Nat.zero_le (u/r))),Nat.div_div_eq_div_mul,
        Nat.div_div_eq_div_mul]
    apply Nat.div_le_div_left _ (by positivity)
    calc
      _ ≤ (r*(u/r+1))*r := Nat.mul_le_mul_right _ (Nat.lt_mul_div_succ _ hr).le
      _ = _ := by rw [Nat.succ_eq_add_one]; ring
  have h := sum_steps _ _ _ step
  omega

#print axioms row_sum
end E307.Shift

