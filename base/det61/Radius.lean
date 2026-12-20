import Checks
open Finset
namespace E307.Det
set_option maxHeartbeats 1500000

/-! A modular triangle inequality over natural numbers. -/
def Weak (h x v : ℕ) : Prop :=
  ∃ y t : ℕ, y ≤ v ∧ t ≤ v ∧ x+y ≡ t [MOD h]

lemma residue (x h : ℕ) : x ≡ x%h [MOD h] := (Nat.mod_mod _ _).symm

lemma weakRadius {h : ℕ} (hh : 0 < h) (x : ℕ) : Weak h x (radius h x) := by
  unfold radius
  by_cases he : x%h ≤ h-x%h
  · rw [min_eq_left he]
    exact ⟨0,x%h,Nat.zero_le _,le_rfl,by rw [add_zero]; exact residue x h⟩
  rw [min_eq_right (le_of_not_ge he)]
  refine ⟨h-x%h,0,le_rfl,Nat.zero_le _,?_⟩
  apply ((residue x h).add_right _).trans
  rw [Nat.add_sub_of_le (Nat.mod_lt x hh).le]
  exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl h)

lemma Weak.plus {h x a w b : ℕ} (hx : Weak h x a) (hw : Weak h w b) :
    Weak h (x+w) (a+b) := by
  obtain ⟨y,t,hy,ht,he⟩ := hx
  obtain ⟨z,u,hz,hu,hf⟩ := hw
  refine ⟨y+z,t+u,add_le_add hy hz,add_le_add ht hu,?_⟩
  rw [show x+w+(y+z) = x+y+(w+z) by ring]
  exact he.add hf

lemma Weak.times {h x a z T : ℕ} (hx : Weak h x a) (hz : z ≤ T) :
    Weak h (x*z) (a*T) := by
  obtain ⟨y,t,hy,ht,he⟩ := hx
  refine ⟨y*z,t*z,Nat.mul_le_mul hy hz,Nat.mul_le_mul ht hz,?_⟩
  rw [← add_mul]
  exact he.mul_right z

lemma Weak.block {h x a c : ℕ} (hx : Weak h x a) (ha : a < radius h c)
    (he : h ∣ c+x) : False := by
  obtain ⟨y,t,hy,ht,heq⟩ := hx
  have h₁ : a < c%h := lt_of_lt_of_le ha (min_le_left _ _)
  have h₂ : a < h-c%h := lt_of_lt_of_le ha (min_le_right _ _)
  have hb : y ≡ c%h+t [MOD h] := by
    have h₃ := ((Nat.modEq_zero_iff_dvd.mpr he).add_right y).symm
    rw [zero_add,add_assoc] at h₃
    exact h₃.trans ((residue c h).add heq)
  change y%h = (c%h+t)%h at hb
  rw [Nat.mod_eq_of_lt (show y<h by omega),Nat.mod_eq_of_lt (show c%h+t<h by omega)] at hb
  omega

theorem poly_sound {M f e T u v r : ℕ} (hM : 0 < M)
    (h : poly M f e T u v r = true) {z : ℕ} (hz : z ≤ T)
    (hd : M ∣ f+e*z+z^2) : False := by
  have hs := weakRadius (Nat.mul_pos hM hM)
  have h₁ := (hs (2*r*f*e + M*(u*e+v*f))).times hz
  have h₂ := (hs (r*(2*f+e*e)+M*(u+v*e))).times (Nat.pow_le_pow_left hz 2)
  have h₃ := (hs (2*r*e+M*v)).times (Nat.pow_le_pow_left hz 3)
  have h₄ := (hs r).times (Nat.pow_le_pow_left hz 4)
  apply (((h₁.plus h₂).plus h₃).plus h₄).block (c := r*f*f+M*u*f) (Nat.blt_eq.mp h)
  obtain ⟨q,hq⟩ := hd
  refine ⟨r*q*q+(u+v*z)*q,?_⟩
  calc
    _ = r*(f+e*z+z^2)^2+M*(u+v*z)*(f+e*z+z^2) := by ring
    _ = _ := by rw [hq]; ring

end E307.Det

