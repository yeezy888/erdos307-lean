import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! Identities and exponents for the large marked divisor argument.
This file has no analytical sieve theorems. -/
namespace E307.Mark19

/-- Matching two lists by *any* permutation removes the mixed terms
provided both centres are the actual list averages. -/
theorem permCentre {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (a b : ι → ℚ) (u v : ℚ)
    (ha : ∑ i, a i = (Fintype.card ι : ℚ) * u)
    (hb : ∑ i, b i = (Fintype.card ι : ℚ) * v) :
    ∑ i, a i * b (σ i) = (Fintype.card ι : ℚ) * u * v +
      ∑ i, (a i - u) * (b (σ i) - v) := by
  have he : ∑ i, b (σ i) = ∑ i, b i := Equiv.sum_comp σ b
  simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, ← Finset.mul_sum, he, ha, hb, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

theorem hyperbola {j t r p k w : ℤ} (h : j*r*p-t*(r+p)=k*w^2) :
    (j*r-t)*(j*p-t)=t^2+j*k*w^2 := by
  linear_combination j*h

theorem localStep {A B y z ℓ s t : ℤ}
    (hB : B=ℓ*y) (h : B-ℓ*A=ℓ^2*s) (hℓ : ℓ ≠ 0)
    (hz : z=y+ℓ*t) : ℓ ∣ z-A := by
  refine ⟨s+t, mul_left_cancel₀ hℓ ?_⟩
  linear_combination ℓ*hz - hB + h

def δ : ℚ := 1963/10000
def ρ : ℚ := 40185/100000
def lam : ℚ := 1003/10000
def β : ℚ := 1002/10000
def γ : ℚ := 2008/10000

theorem margins :
    0 < δ ∧ δ < ρ ∧ 2*ρ+δ=1 ∧ 0 < 2*β ∧ 2*β < γ ∧
    γ < ρ/2 ∧ γ < ρ-2*lam ∧ 1+3*lam < 4*ρ ∧
    9*β > 1-lam ∧ 2*ρ-lam = 7034/10000 ∧
    1/10 < 51/100*δ ∧ 51/100*δ = 100113/1000000 ∧
    51/100*δ < lam ∧ 51/100*δ < β ∧ 51/100*δ < ρ ∧
    (1+lam)/2 < 2*ρ-lam ∧ 3*ρ/2 < 2*ρ-lam ∧ ρ+lam < 2*ρ-lam := by
  norm_num [δ, ρ, lam, β, γ]

#print axioms permCentre
#print axioms hyperbola
#print axioms localStep
#print axioms margins

/- Parameters using the curved collision estimate, Theorem 9.1. -/
namespace Curved
def δ : ℚ := 17/100
def ρ : ℚ := 415/1000
def lam : ℚ := 1032/10000
def β : ℚ := 10315/100000
def γ : ℚ := 2066/10000

theorem margins :
    0 < δ ∧ δ < ρ ∧ 2*ρ+δ=1 ∧ 0 < 2*β ∧ 2*β < γ ∧
    γ < ρ/2 ∧ γ < ρ-2*lam ∧ 1+3*lam < 4*ρ ∧
    9*β > 1-lam ∧ 2*ρ-lam = 7268/10000 ∧
    103/1000 < 606/1000*δ ∧ 606/1000*δ = 10302/100000 ∧
    606/1000*δ < lam ∧ 606/1000*δ < β ∧ 606/1000*δ < ρ ∧
    (1+lam)/2 < 2*ρ-lam ∧ 3*ρ/2 < 2*ρ-lam ∧ ρ+lam < 2*ρ-lam := by
  norm_num [δ, ρ, lam, β, γ]

#print axioms margins
end Curved
end E307.Mark19
