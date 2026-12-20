import Weights13

/-! Exact real inequalities in the tail selection. Each side has total weight 13.
    No convergence or number theoretic estimate is assumed by the arithmetic case split. -/
noncomputable section
namespace E307.Tail13

def energy (a m z : ℝ) := max (a+z) (3*a-3*z/2-3*m/4)
def good (e a b m n z : ℝ) : Prop :=
  energy a m z + energy b n z ≤ 2*(a+b)-2+30*e
def win (e a b m n z : ℝ) : Prop :=
  (a+b+2)/3-(m+n)/4 ≤ z+10*e ∧
  4+2*(a-b)-3*m/2 ≤ z+10*e ∧
  4+2*(b-a)-3*n/2 ≤ z+10*e ∧
  z ≤ (a+b)/2-1+10*e

def fill (e a b m n g : ℝ) : Prop :=
  0 ≤ (a+b)/2-1-g ∧ (a+b)/2-1-g ≤ 13 ∧
  win e a b m n ((a+b)/2-1-g)

variable {e a b m n z g h : ℝ}
lemma win.suffices_for_energy (hw : win e a b m n z) (he : 0 ≤ e) : good e a b m n z := by
  obtain ⟨i,j,k,l⟩ := hw
  unfold good energy
  rcases max_choice (a+z) (3*a-3*z/2-3*m/4) with x|x <;>
    rcases max_choice (b+z) (3*b-3*z/2-3*n/4) with y|y <;>
    rw [x,y] <;> linarith

lemma fill.realize (hf : fill e a b m n g) (he : 0 ≤ e)
    (hz : (a+b)/2-1-g ≤ z) (hu : z ≤ (a+b)/2-1-g+g) :
    good e a b m n z := by
  apply win.suffices_for_energy _ he
  obtain ⟨_,_,i,j,k,l⟩ := hf
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

set_option maxHeartbeats 1500000 in
theorem numeric {r q d x t : ℝ}
    (he : 0 ≤ e) (he1 : e ≤ 1/1000)
    (hg : 0 ≤ g) (hgh : g ≤ h) (hs : h+g ≤ 2+2*e)
    (hr : h ≤ r) (hr2 : r ≤ 2+e) (_hq : g ≤ q) (hq2 : q ≤ 2+e)
    (hl : h+g ≤ r+e ∨ h+g ≤ q+e)
    (hS : a+b = 13+h-r) (hd : a-b=d) (hd0 : 0 ≤ d)
    (hx : r ≤ x) (hx2 : x ≤ 2+e) (hdx : d ≤ x)
    (hc : x=r ∨ r+d ≤ x)
    (ht : 3*q ≤ t) (ht2 : t ≤ 6+3*e) :
    fill e a b x r g ∨ fill e b (a-x) r r g ∨
    win e a (b+(r-h)) r 0 t ∨ fill e t (13+g-q-t) q q h := by
  have hg1 : g ≤ 1+e := by linarith
  by_cases early : 4*d ≤ 3+h+2*r-2*g+10*e
  · left
    unfold fill win
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
  rcases hc.symm with hi|xr
  · left
    unfold fill win
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
  have hd1 : 1 < d := by linarith
  by_cases enough : 6*g ≤ 3+h+r+10*e
  · right; left
    unfold fill win
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
  have gc : 9/11 < g := by linarith
  have hc' : h < 19/17 := by linarith
  have rq : h+g ≤ q+e := hl.resolve_left (by linarith)
  have pr : r-h < 1 := by linarith
  right; right
  rcases le_or_gt t (11/2) with hle|hgt
  · left
    unfold win
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · right
    unfold fill win
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

#print axioms numeric
end E307.Tail13
