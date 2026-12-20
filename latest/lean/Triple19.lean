import Mathlib.Data.Int.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Finite identities underlying the three-squarefree-terms argument.
The analytic estimates and the asymptotic assertion are outside the file. -/
namespace E307.Triple19

def det (u v a b : ℤ) := u^2*b-v^2*a

/-- A common divisor of c₁,c₂ and the difference of the two m's
divides a determinant independent of the two outer prime variables. -/
theorem forced {u v a b r s d : ℤ}
    (h₁ : d ∣ a*r+u) (h₂ : d ∣ b*s+v) (h₃ : d ∣ u*r-v*s) :
    d ∣ det u v a b := by
  obtain ⟨x,hx⟩ := h₁
  obtain ⟨y,hy⟩ := h₂
  obtain ⟨z,hz⟩ := h₃
  refine ⟨b*u*x-a*v*y-a*b*z, ?_⟩
  unfold det
  linear_combination b*u*hx - a*v*hy - a*b*hz

theorem quadratic (k a q v b : ℤ) :
    det (k*q) v (a*q+k) b = k^2*b*q^2-v^2*a*q-v^2*k := by
  unfold det
  ring

/-- Completing the square modulo an arbitrary positive divisor requires
no division by two at the level of this implication. -/
theorem root {A B C x d : ℤ} (h : d ∣ A*x^2+B*x+C) :
    d ∣ (2*A*x+B)^2-(B^2-4*A*C) := by
  rw [show (2*A*x+B)^2-(B^2-4*A*C) = 4*A*(A*x^2+B*x+C) by ring]
  exact dvd_mul_of_dvd_right h _

theorem slope {a b c d m n z T u v : ℤ} (hu : a*c=T) (hv : b*d=T)
    (h₁ : u*c=z-m) (h₂ : v*d=z-n) :
    c*d*(a*v-b*u)=T*(m-n) := by
  linear_combination d*v*hu - c*u*hv - T*h₁ + T*h₂

theorem margins :
    (1/2000:ℚ)*10 < 1/100 ∧
    (21/20:ℚ)+1/2-3 < -1 ∧
    (7/100:ℚ)*21/20 < 2*(5/100) ∧
    (7/100:ℚ)/20 < 11/1000 ∧
    (20/21:ℚ)+3/63=1 ∧
    (7/100:ℚ)*2+7/10 < 1 := by
  norm_num

#print axioms forced
#print axioms quadratic
#print axioms root
#print axioms slope
#print axioms margins
end E307.Triple19
