import SquareTail19
import Mathlib.Tactic.FieldSimp

/-!
Finite combinatorics behind the recursive small interval estimate.
Weights here are logarithms to the base of the requested precision.
No asymptotic or probabilistic assertion is assumed as an axiom.
-/
open Finset E307.Dec19 E307.SquareTail19
noncomputable section
namespace E307.Half19
variable {A : Bag} {w : Weight} {a b m z : ℝ}

def Step (a b : ℝ) := 0 ≤ a ∧ a ≤ 1/2 ∧ (3-2*a)*b = 1

lemma step_info (h : Step a b) :
    0 ≤ b ∧ b ≤ 1/2 ∧ 3*b ≤ 1+a ∧ b-a ≤ 1-2*b := by
  obtain ⟨ha,hb,h⟩ := h
  have h0 : 0 < 3-2*a := by linarith
  have h1 : 0 ≤ b := by nlinarith
  have h2 : b ≤ 1/2 := by nlinarith
  have h3 : 3*b ≤ 1+a := by nlinarith [mul_le_mul_of_nonneg_left h2 ha]
  exact ⟨h1,h2,h3,by linarith⟩

lemma big (s : Step a b) (h : 1/3 ≤ m) (hu : m ≤ 2*b) :
    b ≤ m+a*m ∧ b ≤ 1-m+a*m := by
  have he := (step_info s).2.2.1
  obtain ⟨ha,hb,hq⟩ := s
  exact ⟨by nlinarith,by nlinarith [mul_nonneg (by linarith : 0 ≤ 1-a) (by linarith : 0 ≤ 2*b-m)]⟩

lemma small (s : Step a b) (h : m ≤ 1/3)
    (h1 : 1-m ≤ 2*z) (h2 : 2*z ≤ 1+m) :
    b ≤ z+a*m ∧ b ≤ 1-z+a*m := by
  have he := (step_info s).2.2.1
  have hb := s.2.1
  have f := mul_nonneg (by linarith : 0 ≤ 1/2-a) (by linarith : 0 ≤ 1/3-m)
  exact ⟨by nlinarith,by nlinarith⟩

/-- Pick one divisor, with a lower bound for every one of its factors.
The result handles both sides of the nearest crossing. -/
theorem deletion (s : Step a b) (hp : ∀ p ∈ A, 0 ≤ w p)
    (hu : ∀ p ∈ A, w p ≤ 2*b) (ht : b ≤ wt w A) :
    ∃ U ⊆ A, ∃ m : ℝ, 0 ≤ m ∧ (∀ p ∈ U, m ≤ w p) ∧
      b ≤ wt w U + a*m ∧ b ≤ 1 - wt w U + a*m := by
  by_cases he : ∃ p ∈ A, 1/3 ≤ w p
  · obtain ⟨p,hp',ht'⟩ := he
    refine ⟨{p},singleton_subset_iff.mpr hp',w p,hp p hp',?_,?_⟩
    · intro i hi
      rw [mem_singleton.mp hi]
    · rw [wt_single]
      exact big s ht' (hu p hp')
  push Not at he
  by_cases hx : wt w A < 1/2
  · exact ⟨A,Subset.rfl,0,le_rfl,hp,by linarith,by linarith⟩
  obtain ⟨U,hs,hr⟩ := reach (not_lt.mp hx)
  have hn : U.Nonempty := by
    by_contra h
    have hn' := hr.1
    rw [not_nonempty_iff_eq_empty.mp h,wt_empty] at hn'
    linarith
  obtain ⟨p,hu',hm⟩ := exists_min_image U w hn
  have h1 := hr.1
  have h2 := hr.2 p hu'
  have h3 := he p (hs hu')
  have h4 := hp p (hs hu')
  by_cases hz : 2 * wt w U ≤ 1 + w p
  · exact ⟨U,hs,w p,h4,hm,small s h3.le (by linarith) hz⟩
  have hz' := wt_erase w hu'
  exact ⟨U.erase p,(erase_subset _ _).trans hs,w p,h4,
    fun i hi => hm i (mem_of_mem_erase hi),small s h3.le (by linarith) (by linarith)⟩

theorem exponent (t : ℝ) (ht : 1 ≤ t) :
    Step ((t-1)/(2*t-1)) ((2*t-1)/(4*t-1)) := by
  have h : 0 < 2*t-1 := by linarith
  have h' : 0 < 4*t-1 := by linarith
  refine ⟨div_nonneg (by linarith) h.le,(div_le_iff₀ h).mpr (by linarith),?_⟩
  rw [← mul_div_assoc,div_eq_iff h'.ne', one_mul, sub_mul, mul_assoc,
    div_mul_cancel₀ (t-1) h.ne']
  ring

#print axioms deletion
#print axioms exponent
end E307.Half19
