import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Finite algebra for the shifted-prime product argument. The analytic estimate
itself, the sieve, and the number-theoretic existence problem are not axioms
or conclusions of this file.
-/
namespace E307.Kloosterman19

theorem shift (r p a b m : ℤ) (h : b*m = b*r*p+a*(r+p)) :
    (b*r+a)*(b*p+a) = a^2+b^2*m := by
  linear_combination -b*h

/-- The list of exponents obtained by substituting 7/64. -/
theorem parameters (θ : ℚ) (hθ : θ=7/64) :
    1-(1-2*θ)/(12-28*θ) = 261/286 ∧
    1/2-(2-7*θ)/(6-14*θ) = 32/143 ∧
    1/2-(2-7*θ)/(14-28*θ) = 271/700 := by
  subst θ
  norm_num

def saving (ρ δ u v : ℝ) : Prop :=
  ρ * (1+2*u+4*v) < 3/2 + 2*v - δ

theorem range (ρ : ℝ) :
    ρ < 557/1064 ↔ ∃ δ : ℝ, 0 < δ ∧
    saving ρ δ (11/12) (1/6) ∧ saving ρ δ (261/286) (32/143) ∧
    saving ρ δ (25/28) (271/700) ∧ saving ρ δ 0 1 := by
  unfold saving
  constructor
  · intro h
    refine ⟨557/1064-ρ, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨δ,hδ,_,h,_,_⟩
    linarith

theorem choose (η : ℝ) (h : η < 557/2128) :
    ∃ e t r s : ℝ, η < e ∧ 1/4 < e ∧ 2*e < t ∧ t < r ∧ r < s ∧
       s < 557/1064 ∧ t < 4*e ∧ e+s < 1 := by
  let a := max η (1/4)
  have ha : a < 557/2128 := max_lt h (by norm_num)
  have h1 : η ≤ a := le_max_left _ _
  have h2 : 1/4 ≤ a := le_max_right _ _
  let d := (557/2128-a)/4
  refine ⟨a+d, 2*a+3*d, 2*a+4*d, 2*a+5*d, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    unfold d <;> linarith

/-- For two added primes p,q, let u be the added sum and let t²≥pq.
The hypotheses include u≥1/p+1/q. -/
theorem two_primes (p q t u v a b : ℝ)
    (hp : 0 < p) (hq : 0 < q) (ht : 0 < t) (hpq : p*q ≤ t^2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : a*b=1) (h : p+q ≤ u*(p*q)) :
    2*b ≤ ((a+u)*(b+v)-1)*t := by
  have hpq' := mul_pos hp hq
  have h0 : 4*(p*q) ≤ (p+q)^2 := by nlinarith [sq_nonneg (p-q)]
  have hsq : 4 ≤ u^2*(p*q) := by
    apply le_of_mul_le_mul_right _ hpq'
    nlinarith only [h0, pow_le_pow_left₀ (add_pos hp hq).le h 2]
  have huv : 2 ≤ u*t := by
    nlinarith [mul_le_mul_of_nonneg_left hpq (sq_nonneg u), mul_nonneg hu ht.le]
  have h1 := mul_le_mul_of_nonneg_left huv hb
  have h2 := mul_nonneg (mul_nonneg (add_nonneg ha hu) hv) ht.le
  nlinarith only [h1,h2,congrArg (fun w => w * t) he]

#print axioms shift
#print axioms parameters
#print axioms range
#print axioms choose
#print axioms two_primes
end E307.Kloosterman19
