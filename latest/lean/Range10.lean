import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Selection of two blocks for the projective-label square sieve.
Limit weights are in base X^(1/10). This is the finite real inequalities
and the determinant identity, not a formal proof of the analytic bounds.
-/
namespace E307.Range10

/-- A common projective residue criterion, with no division in the ring. -/
theorem det_trans {R : Type*} [CommRing R] (a b c d e f u v : R)
    (h : u*c + v*d = 1) (h1 : a*d-b*c=0) (h2 : c*f-d*e=0) :
    a*f-b*e=0 := by
  calc
    _ = (u*c+v*d)*(a*f-b*e) := by rw [h, one_mul]
    _ = (u*a+v*b)*(c*f-d*e)+(u*e+v*f)*(a*d-b*c) := by ring
    _ = 0 := by rw [h1,h2]; ring

def Ready (S d m n g : ℝ) : Prop :=
  8+4*g ≤ S+m+n ∧ 8+3*d ≤ S+2*m ∧ 8-3*d ≤ S+2*n

/-- The two diagonal and two off-diagonal choices of a Cauchy bound. -/
theorem cases4 {S d m n g z a b : ℝ} (ok : Ready S d m n g)
    (hS : S=a+b) (hd : d=a-b) (hl : S/4+1-(m+n)/4 ≤ z)
    (hu : z ≤ S/4+1-(m+n)/4+g) :
    (a+z)+(b+z) ≤ 2*S-2 ∧ (5*a/2-z-m/2)+(b+z) ≤ 2*S-2 ∧
    (a+z)+(5*b/2-z-n/2) ≤ 2*S-2 ∧
    (5*a/2-z-m/2)+(5*b/2-z-n/2) ≤ 2*S-2 := by
  obtain ⟨i,j,k⟩ := ok
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

variable {h g p r d x q y l : ℝ}

set_option maxHeartbeats 1600000 in
/-- First try the tail, then put the whole prefix in the lighter part.
Any failure forces a narrow set of possibilities. -/
theorem choose (hg : 0 ≤ g) (hh : g ≤ h) (hm : h+g ≤ 2)
    (hp : 0 ≤ p) (hr : r=h+p) (hx : r ≤ x) (hu : x ≤ 2)
    (hd : 0 ≤ d) (hb : d ≤ x) (hs : x=r ∨ r+d ≤ x) :
    Ready (10-p) d x r g ∨ Ready 10 (d-p) x 0 g ∨
      (x=r ∧ 1+h/2 < r ∧ (2+r)/4 < g ∧ 6/7 < g ∧ p<g ∧ 1<d) := by
  have hg1 : g ≤ 1 := by linarith
  have h1 : 8+4*g ≤ 10-p+x+r := by linarith
  have h2 : 8-3*d ≤ 10-p+2*r := by linarith
  by_cases H : 8+3*d ≤ 10-p+2*x
  · exact Or.inl ⟨h1,H,h2⟩
  right
  have he : x=r := by rcases hs with hz|hz; exact hz; exfalso; linarith
  have ha : 1+h/2 < r := by linarith
  by_cases G : 8+4*g ≤ 10+x+0
  · exact Or.inl ⟨G,by linarith,by linarith⟩
  exact Or.inr ⟨he,ha,by linarith,by linarith,by linarith,by linarith⟩

/-- The two single-prime bounds and the six-factor case.
q is the other witness; l is the largest weight on the first side. -/
theorem finish (hg : 6/7 < g) (hh : g ≤ h) (hp : p<g)
    (hr : r=h+p) (ha : 1+h/2 < r) (hq : q=y+g)
    (hy : h ≤ y) (hu : q ≤ 2) :
    (1/2 ≤ p ∧ p+1/2 ≤ r ∧ p+1/2 ≤ q) ∨
    (1/2 ≤ y ∧ y+1/2 ≤ q ∧ y+1/2 ≤ l) ∨
    (p < 1/2 ∧ 3/2 < r ∧ l < 5/3) := by
  by_cases h1 : 1/2 ≤ p
  · exact Or.inl ⟨h1,by linarith,by linarith⟩
  right
  by_cases h2 : y+1/2 ≤ l
  · exact Or.inl ⟨by linarith,by linarith,h2⟩
  exact Or.inr ⟨by linarith,by linarith,by linarith⟩

theorem six (n : ℕ) (h : 19/2 < (n:ℝ)*5/3) (h' : (n:ℝ)*3/2 ≤ 10) :
    n=6 := by
  have h1 : (5:ℝ)<n := by linarith
  have h2 : (n:ℝ)<7 := by linarith
  have h3 : 5 < n := by exact_mod_cast h1
  have h4 : n < 7 := by exact_mod_cast h2
  omega

theorem imbalance {a b : ℝ} (ha : a ≤ 3*(5/3)) (hb : 3*(3/2) ≤ b)
    (hd : 1 < d) (hm : d ≤ a-b) : False := by
  linarith

#print axioms det_trans
#print axioms cases4
#print axioms choose
#print axioms finish
#print axioms six
#print axioms imbalance
end E307.Range10
