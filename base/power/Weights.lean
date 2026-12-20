import Tensor

open Finset
namespace E307.PS


variable {ι κ F G : Type} [Fintype κ] [DecidableEq κ]
  [Field F] [Fintype F] [DecidableEq F] [Field G] [Fintype G] [DecidableEq G]

def group (s : Finset ι) (l : ι → κ) (w : ι → ℤ) (i : κ) : ℤ :=
  ∑ x ∈ s, if l x = i then w x else 0

def coincidences (s : Finset ι) (l : ι → κ) : ℤ :=
  ∑ x ∈ s, ∑ y ∈ s, if l x = l y then (1:ℤ) else 0

theorem group_sum (s : Finset ι) (l : ι → κ) (w : ι → ℤ) (f : κ → ℤ) :
    ∑ i, group s l w i * f i = ∑ x ∈ s, w x * f (l x) := by
  simp only [group,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem group_form (s : Finset ι) (l : ι → κ) (w : ι → ℤ) (f : κ → κ → ℤ) :
    ∑ i, ∑ j, group s l w i * group s l w j * f i j =
    ∑ x ∈ s, ∑ y ∈ s, w x * w y * f (l x) (l y) := by
  simp only [mul_assoc, ← mul_sum]
  rw [group_sum]
  exact sum_congr rfl fun x _ => by rw [group_sum]

theorem group_sq (s : Finset ι) (l : ι → κ) (w : ι → ℤ) :
    ∑ i, group s l w i ^ 2 =
    ∑ x ∈ s, ∑ y ∈ s, if l x = l y then w x * w y else 0 := by
  have e := group_form s l w (fun i j => if i=j then 1 else 0)
  simpa [mul_ite, sq] using e

theorem group_sq_le (s : Finset ι) (l : ι → κ) {w : ι → ℤ}
    (hw : ∀ x ∈ s, |w x| ≤ 1) :
    ∑ i, group s l w i ^ 2 ≤ coincidences s l := by
  rw [group_sq,coincidences]
  refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
  split
  · apply (le_abs_self _).trans
    rw [abs_mul]
    simpa using mul_le_mul (hw x hx) (hw y hy) (abs_nonneg _) (by decide : (0:ℤ) ≤ 1)
  · exact le_rfl

theorem counted_form (hf : ringChar F ≠ 2) (hg : ringChar G ≠ 2)
    (s : Finset ι) (l : ι → F × G) {w : ι → ℤ} (hw : ∀ x ∈ s, |w x| ≤ 1)
    {R : ℤ} (hr : 0 < R) (hs : (Fintype.card F:ℤ)*Fintype.card G ≤ R^2) :
    |∑ x ∈ s, ∑ y ∈ s, w x * w y * charPair (l x) (l y)| ≤ R * coincidences s l := by
  rw [← group_form s l w charPair]
  exact (form₂ hf hg _ hr hs).trans (mul_le_mul_of_nonneg_left (group_sq_le s l hw) hr.le)

end E307.PS

