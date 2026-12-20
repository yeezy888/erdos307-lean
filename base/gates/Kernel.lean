import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field

open Finset
namespace E307.PS

/-! The elementary correlation and an integer version of the two-prime operator bound. -/
variable {F G : Type} [Field F] [Fintype F] [DecidableEq F]
  [Field G] [Fintype G] [DecidableEq G]

theorem character_corr (h : ringChar F ≠ 2) (a b : F) :
    ∑ t : F, quadraticChar F (t-a) * quadraticChar F (t-b) =
    (if a = b then (Fintype.card F:ℤ) else 0) - 1 := by
  by_cases e : a = b
  · subst b
    have hh (t : F) : quadraticChar F (t-a) * quadraticChar F (t-a) =
        1 - (if a = t then 1 else 0 : ℤ) := by
      by_cases ht : a = t
      · simp [ht]
      · rw [if_neg ht,← sq,quadraticChar_sq_one (sub_ne_zero.mpr (Ne.symm ht)),sub_zero]
    simp only [hh, sum_sub_distrib]
    simp
  let f : F → F := fun t => 1 + (b-a)*(t-b)⁻¹
  have bij : Function.Bijective f := by
    have h₁ : Function.Bijective (fun t : F => t-b) := (Equiv.subRight b).bijective
    have h₂ : Function.Bijective (fun t : F => t⁻¹) := inv_involutive.bijective
    have h₃ : Function.Bijective (fun t : F => (b-a)*t) :=
      (Equiv.mulLeft₀ _ (sub_ne_zero.mpr (Ne.symm e))).bijective
    exact (Equiv.addLeft (1:F)).bijective.comp (h₃.comp (h₂.comp h₁))
  have hf : ∑ t : F, quadraticChar F (f t) = 0 := by
    exact (Fintype.sum_bijective f bij _ _ (fun _ => rfl)).trans (quadraticChar_sum_zero h)
  have hpt (t : F) : quadraticChar F (t-a)*quadraticChar F (t-b) =
      quadraticChar F (f t) - (if b = t then 1 else 0 : ℤ) := by
    by_cases ht : b = t
    · simp [ht, f]
    have hne := sub_ne_zero.mpr (Ne.symm ht)
    have ht' : t-a = f t * (t-b) := by unfold f; field_simp; ring
    rw [if_neg ht,sub_zero,ht',map_mul,mul_assoc,← sq,quadraticChar_sq_one hne,mul_one]
  simp only [hpt,sum_sub_distrib,hf]
  simp [e]

theorem contract (h : ringChar F ≠ 2) (w : F → ℤ) :
    ∑ t : F, (∑ y : F, quadraticChar F (t-y) * w y)^2 ≤
    (Fintype.card F:ℤ) * ∑ y : F, (w y)^2 := by
  have eq :
      ∑ t : F, (∑ y : F, quadraticChar F (t-y) * w y)^2 =
      (Fintype.card F:ℤ) * ∑ y : F, (w y)^2 - (∑ y, w y)^2 := by
    simp only [sq,sum_mul,mul_sum]
    rw [sum_comm]
    simp only [← sum_sub_distrib,← mul_assoc]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    have hh (a b : F) :
        (∑ t : F, quadraticChar F (t-a) * w a * quadraticChar F (t-b) * w b) =
        (if a = b then (Fintype.card F:ℤ)*w a*w b else 0) - w a*w b := by
      calc
        _ = (∑ t : F, quadraticChar F (t-a)*quadraticChar F (t-b)) * w a*w b := by
          rw [sum_mul,sum_mul]; exact sum_congr rfl (by intros; ring)
        _ = _ := by rw [character_corr h]; split <;> ring
    simp only [hh,sum_sub_distrib]
    simp
  rw [eq]
  exact sub_le_self _ (sq_nonneg _)

end E307.PS

