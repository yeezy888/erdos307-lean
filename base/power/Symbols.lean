import Weights
import PrimeMass
open Finset
namespace E307.PS


/-! A slope is always defined. If its denominator vanishes, its weight is zero. -/
def det (A B : Bag) : ℤ := (N A:ℤ)*D B - (N B:ℤ)*D A
def obstruction (A B : Bag) : ℤ := (D A:ℤ)*D B*det A B

abbrev Aux := {p : ℕ // p.Prime ∧ p ≠ 2}
instance primeAux (p : Aux) : Fact (Nat.Prime p.val) := ⟨p.property.1⟩

def slope (p : Aux) (A : Bag) : ZMod p.val := (N A : ZMod p.val) / D A
def chi (p : Aux) (t : ZMod p.val) : ℤ := quadraticChar (ZMod p.val) t
def symbol (p : Aux) (m : ℤ) (A B : Bag) : ℤ :=
  chi p m * chi p (D A) * chi p (D B) * chi p (slope p A - slope p B)
def label (p q : Aux) (A : Bag) := (slope p A,slope q A)

variable {p q : Aux} {m : ℤ} {A B : Bag}

theorem unit_mul {x y : ℤ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x*y| ≤ 1 := by
  rw [abs_mul]
  simpa using mul_le_mul hx hy (abs_nonneg _) (by decide : (0:ℤ) ≤ 1)

theorem chi_le (p : Aux) (x : ZMod p.val) : |chi p x| ≤ 1 := by
  unfold chi
  by_cases hx : x=0
  · rw [hx,quadraticChar_zero]; decide
  rcases quadraticChar_dichotomy hx with h | h <;> rw [h] <;> decide

theorem symbol_le (p : Aux) (m : ℤ) (A B : Bag) : |symbol p m A B| ≤ 1 :=
  unit_mul (unit_mul (unit_mul (chi_le _ _) (chi_le _ _)) (chi_le _ _)) (chi_le _ _)

theorem good_at (h : ¬(p.val:ℤ) ∣ obstruction A B) :
    (D A:ZMod p.val) ≠ 0 ∧ (D B:ZMod p.val) ≠ 0 ∧ (det A B:ZMod p.val) ≠ 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,obstruction] at h
  simp only [Int.cast_mul,Int.cast_natCast,mul_eq_zero,not_or] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem det_slope (h : ¬(p.val:ℤ) ∣ obstruction A B) :
    (det A B:ZMod p.val) = (D A:ZMod p.val)*D B*(slope p A-slope p B) := by
  obtain ⟨ha,hb,_⟩ := good_at h
  unfold det slope
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  field_simp

theorem slope_dvd (h : slope p A = slope p B) : (p.val:ℤ) ∣ obstruction A B := by
  by_contra hh
  apply (good_at hh).2.2
  rw [det_slope hh,h,sub_self,mul_zero]

theorem symbol_good {d : ℕ} (e : det A B = m*d^2)
    (h : ¬(p.val:ℤ) ∣ obstruction A B) : symbol p m A B = 1 := by
  have hm : (det A B:ZMod p.val) = (m:ZMod p.val)*(d:ZMod p.val)^2 := by
    rw [e]; simp
  have hu := (good_at h).2.2
  rw [hm] at hu
  have hmd : (m:ZMod p.val)*(d:ZMod p.val) ≠ 0 := by
    intro hv; apply hu
    rw [sq,← mul_assoc,hv,zero_mul]
  unfold symbol chi
  rw [← map_mul,← map_mul,← map_mul, mul_assoc (m:ZMod p.val),mul_assoc (m:ZMod p.val),
    ← det_slope h,hm]
  rw [show (m:ZMod p.val)*((m:ZMod p.val)*(d:ZMod p.val)^2) =
        ((m:ZMod p.val)*(d:ZMod p.val))^2 by ring]
  exact quadraticChar_sq_one' hmd

theorem symbol_zero (h : (p.val:ℤ) ∣ obstruction A B) : symbol p m A B = 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,obstruction] at h
  simp only [Int.cast_mul,Int.cast_natCast,mul_eq_zero] at h
  unfold symbol chi
  rcases h with (h | h) | h
  · rw [h,quadraticChar_zero]; ring
  · rw [h,quadraticChar_zero]; ring
  by_cases ha : (D A:ZMod p.val) = 0
  · rw [ha,quadraticChar_zero]; ring
  by_cases hb : (D B:ZMod p.val) = 0
  · rw [hb,quadraticChar_zero]; ring
  have he : slope p A = slope p B := by
    unfold slope
    rw [div_eq_div_iff ha hb]
    unfold det at h
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,sub_eq_zero] using h
  rw [he,sub_self,quadraticChar_zero,mul_zero]

theorem tensor_estimate {R : ℕ} (hp : p.val ≤ R) (hq : q.val ≤ R)
    (s : Finset Bag) (m : ℤ) :
    ∑ A ∈ s, ∑ B ∈ s, symbol p m A B * symbol q m A B ≤ R * coincidences s (label p q) := by
  let w := fun A : Bag => chi p (D A) * chi q (D A)
  have hnorm : ∀ A ∈ s, |w A| ≤ 1 := fun _ _ => unit_mul (chi_le _ _) (chi_le _ _)
  have hp' : ringChar (ZMod p.val) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact p.property.2
  have hq' : ringChar (ZMod q.val) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact q.property.2
  have hR : 0 < (R:ℤ) := by exact_mod_cast p.property.1.pos.trans_le hp
  have h := counted_form hp' hq' s (label p q) hnorm hR (by
    rw [ZMod.card,ZMod.card,sq]
    exact_mod_cast Nat.mul_le_mul hp hq)
  have e : (∑ A ∈ s, ∑ B ∈ s, symbol p m A B * symbol q m A B) =
      (chi p m * chi q m) * ∑ A ∈ s, ∑ B ∈ s, w A*w B*charPair (label p q A) (label p q B) := by
    simp only [mul_sum]
    refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
    simp only [w,symbol,chi,charPair,label]
    ring
  rw [e]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (unit_mul (chi_le _ _) (chi_le _ _))).trans h

end E307.PS

