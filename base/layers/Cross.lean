import Scale

open Finset
namespace E307.PS


/-! A rectangular version of the two-prime argument. The row and column
    samples may have completely different sizes. -/
variable {F G ι κ : Type} [Field F] [Fintype F] [DecidableEq F]
  [Field G] [Fintype G] [DecidableEq G] [Fintype κ] [DecidableEq κ]

theorem group_cross (s t : Finset ι) (l k : ι → κ) (w z : ι → ℤ) (f : κ → κ → ℤ) :
    ∑ i, ∑ j, group s l w i * group t k z j * f i j =
    ∑ x ∈ s, ∑ y ∈ t, w x * z y * f (l x) (k y) := by
  simp only [mul_assoc, ← mul_sum]
  rw [group_sum]
  exact sum_congr rfl fun x _ => by rw [group_sum]

theorem cross_form (hf : ringChar F ≠ 2) (hg : ringChar G ≠ 2) (w z : F × G → ℤ)
    {R : ℤ} (hr : 0 < R) (hs : (Fintype.card F:ℤ)*Fintype.card G ≤ R^2)
    (U V : ℤ) :
    2*U*V*(∑ i : F × G, ∑ j, w i*z j*charPair i j) ≤
      R*(V^2*(∑ i, (w i)^2)+U^2*(∑ j, (z j)^2)) := by
  let f (i : F × G) := ∑ j, charPair i j * z j
  have hh : (∑ i, ∑ j, w i*z j*charPair i j) = ∑ i, w i*f i := by
    unfold f
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [hh]
  have hb : ∑ i, (f i)^2 ≤ R^2 * ∑ j, (z j)^2 :=
    (contract₂ hf hg z).trans (mul_le_mul_of_nonneg_right hs
      (sum_nonneg fun _ _ => sq_nonneg _))
  apply le_of_mul_le_mul_left _ hr
  calc
    _ ≤ (R*V)^2 * (∑ i, (w i)^2) + U^2 * ∑ i, (f i)^2 := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_le_sum (fun i _ => by nlinarith [sq_nonneg (R*V*w i-U*f i)])
    _ ≤ (R*V)^2 * (∑ i, (w i)^2) + U^2 * (R^2 * ∑ j, (z j)^2) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hb (sq_nonneg U)) _
    _ = _ := by ring

theorem cross_count (hf : ringChar F ≠ 2) (hg : ringChar G ≠ 2)
    (s t : Finset ι) (l k : ι → F × G) {w : ι → ℤ} (hw : ∀ x, |w x| ≤ 1)
    {R : ℤ} (hr : 0 < R) (hs : (Fintype.card F:ℤ)*Fintype.card G ≤ R^2)
    (U V : ℤ) :
    2*U*V*(∑ x ∈ s, ∑ y ∈ t, w x * w y * charPair (l x) (k y)) ≤
    R*(V^2*coincidences s l+U^2*coincidences t k) := by
  rw [← group_cross s t l k w w charPair]
  refine (cross_form hf hg _ _ hr hs U V).trans ?_
  apply mul_le_mul_of_nonneg_left _ hr.le
  exact add_le_add (mul_le_mul_of_nonneg_left (group_sq_le s l (fun x _ => hw x)) (sq_nonneg V))
    (mul_le_mul_of_nonneg_left (group_sq_le t k (fun x _ => hw x)) (sq_nonneg U))

end E307.PS

