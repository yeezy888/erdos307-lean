import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Finite calculations for the gap argument. No prime distribution,
oscillatory sums, or statements of existence are axiomatized. -/
namespace E307.Gap19
noncomputable section

theorem pairing (u v x y : ℝ) :
    u*x*(y-v) - v*y*(x-u) = y*(u*v+(u-v)*x)-u*v*x := by ring

theorem recurrence (S a b x : ℤ) :
    S*x-(a*x+b) = (S-a)*x-b := by ring

def h : ℝ := 394/1000
def r : ℝ := 4422/10000
def R : ℝ := 4425/10000
def B : ℝ := (2-h)*R-h
def e : ℝ := 1-2*h

theorem setup :
    (123/100:ℝ)-2*h < r ∧ r < R ∧ R < 1-h ∧
    B = 316655/1000000 ∧ B < r ∧ B < h ∧ B+h < 1 ∧
    3*B < 1 ∧ B+e < 1-h ∧ 5*(B+e) < 6*r ∧
    h+B-(R-r) > (2-h)*r ∧ (2-h)*(1-R)+2*h-2 = -B := by
  norm_num [h,r,R,B,e]

/-- First derivative and rational spacing costs in all three ranges. -/
theorem common {j l w k : ℝ} (hw : 0 ≤ w) (hj : j ≤ B)
    (hl : l ≤ j) (hc : 2*k ≤ j+e+w) :
    k+l-w ≤ min (1-h+w) (h+k) ∧ k ≤ min (1-h+w) (h+k) := by
  have hh : 0 ≤ h := by norm_num [h]
  have hb : B < h := by norm_num [B,h,R]
  have hb' : 3*B < 1 := by norm_num [B,h,R]
  have he : e = 1-2*h := rfl
  constructor <;> apply le_min <;> linarith

/-- Cost of the two elementary packing arguments. -/
theorem packing {k l w : ℝ} :
    (k-w ≤ l → k-l+(R-r)-w ≤ R-r) ∧
    (l ≤ k-w → 2*(k-w) ≤ R → k+l-r-w ≤ R-r) := by
  exact ⟨fun _ => by linarith, fun _ _ => by linarith⟩

/-- Low and high frequencies of the Mellin integral, respectively. -/
theorem moment {j l w k T : ℝ} (hw : 0 ≤ w)
    (hj : j ≤ B) (hk : k ≤ j) (hc : 2*k ≤ j+e+w)
    (hl : l ≤ k-w) (ht : T=2*(k-w)) (hlarge : R < T) :
    T ≤ min (1-h+w) (h+k) ∧
    k+l-T+(R-r)-w ≤ R-r ∧ k-r+(T+R-w)/6 < 0 := by
  have h1 : B < h := by norm_num [B,h,R]
  have h2 : B+e < 1-h := by norm_num [B,h,R,e]
  have h3 : 5*(B+e) < 6*r := by norm_num [B,h,R,e,r]
  have h4 : T ≤ B+e-w := by linarith
  have h5 : R+w < B+e := by linarith
  refine ⟨le_min (by linarith) (by linarith), by linarith, ?_⟩
  linarith

/-- Signed error and ratio after adjoining one prime. -/
theorem sign (u x : ℝ) (hu : 0 < u) (hx : 0 < x) :
    (1/x - 1/u)*(u*x) = u-x := by
  have h₁ : 1/x*x = (1:ℝ) := div_mul_cancel₀ _ hx.ne'
  have h₂ : 1/u*u = (1:ℝ) := div_mul_cancel₀ _ hu.ne'
  linear_combination u*h₁ - x*h₂

#print axioms pairing
#print axioms recurrence
#print axioms setup
#print axioms common
#print axioms packing
#print axioms moment
#print axioms sign
end
end E307.Gap19
