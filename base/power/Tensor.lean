import Kernel

open Finset
namespace E307.PS


variable {F G : Type} [Field F] [Fintype F] [DecidableEq F]
  [Field G] [Fintype G] [DecidableEq G]

def charPair (x y : F × G) : ℤ :=
  quadraticChar F (x.1-y.1) * quadraticChar G (x.2-y.2)

theorem contract₂ (hf : ringChar F ≠ 2) (hg : ringChar G ≠ 2) (w : F × G → ℤ) :
    ∑ s : F × G, (∑ t : F × G, charPair s t * w t)^2 ≤
    (Fintype.card F:ℤ) * Fintype.card G * ∑ t, (w t)^2 := by
  let z (j : G) (x : F) := ∑ y : G, quadraticChar G (j-y)*w (x,y)
  have h (i : F) (j : G) :
      ∑ t : F × G, charPair (i,j) t * w t =
      ∑ x : F, quadraticChar F (i-x) * z j x := by
    rw [Fintype.sum_prod_type]
    simp only [z, mul_sum, charPair, mul_assoc]
  rw [Fintype.sum_prod_type]
  simp only [h]
  rw [sum_comm]
  refine (sum_le_sum (fun j _ => contract hf (z j))).trans ?_
  rw [← mul_sum,sum_comm,mul_assoc,Fintype.sum_prod_type]
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
  rw [mul_sum]
  exact sum_le_sum fun x _ => contract hg (fun y => w (x,y))

theorem form₂ (hf : ringChar F ≠ 2) (hg : ringChar G ≠ 2) (w : F × G → ℤ)
    {R : ℤ} (hr : 0 < R) (hs : (Fintype.card F:ℤ)*Fintype.card G ≤ R^2) :
    |∑ s : F × G, ∑ t, w s * w t * charPair s t| ≤ R * ∑ t, (w t)^2 := by
  let f (s : F × G) := ∑ t, charPair s t * w t
  have hh : (∑ s, ∑ t, w s * w t * charPair s t) = ∑ s, w s * f s := by
    unfold f
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [hh]
  have hb : ∑ s, (f s)^2 ≤ R^2 * ∑ t, (w t)^2 :=
    (contract₂ hf hg w).trans (mul_le_mul_of_nonneg_right hs
      (sum_nonneg fun _ _ => sq_nonneg _))
  have h : 2*R * |∑ s, w s * f s| ≤ R^2 * ∑ t, (w t)^2 + ∑ s, (f s)^2 := by
    apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity))
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    cases le_total 0 (w x * f x) with
    | inl e => rw [abs_of_nonneg e]; nlinarith [sq_nonneg (R*w x - f x)]
    | inr e => rw [abs_of_nonpos e]; nlinarith [sq_nonneg (R*w x + f x)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*R)
  linarith

end E307.PS

