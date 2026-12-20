import Scale
import Mathlib.Tactic.GCongr
open Finset
namespace E307.PS

variable {x y : Bag × Bag} {A B C P Q S : Bag} {p q d H T J : ℕ}
  {F : Finset (Bag × Bag)}
variable {r s W : ℕ}

set_option maxHeartbeats 800000

/-! Exact exponent accounting. We clear W^2 in each energy before multiplying. -/
theorem side_bound (hr : 3 ≤ r) (hj : r^2 ≤ 2^J) (hw : 0 < W) :
    (∑ d ∈ Ico W (2*W), (events (pool (r^2)) d).card) * W^2 ≤
      r^2 * (W^3 + 3208*J^5*r^5) := by
  have hh : r ≤ 2^J := (show r ≤ r^2 by nlinarith).trans hj
  have h := energy_bound (ds := Ico W (2*W)) (pool_ok (r^2)) hj hr hh le_rfl hw
    (fun _ hd => (mem_Ico.mp hd).1)
  rw [Nat.card_Ico,show 2*W-W = W by omega] at h
  calc
    _ ≤ _ := Nat.mul_le_mul_right (W^2) h
    _ = W^3*r^2 + 2*(J*(r^2)^2/W^2 * W^2)*(1604*J^4*r*r^2) := by ring
    _ ≤ W^3*r^2 + 2*(J*(r^2)^2)*(1604*J^4*r*r^2) := by
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _))) _
    _ = _ := by ring

theorem box_pre (h : Scales T J r s W) :
    (box r s W).card^2 * W^4 ≤
      (r*s)^2 * ((W^3+3208*J^5*r^5)*(W^3+3208*J^5*s^5)) := by
  obtain ⟨hr,hs,h₁,h₂,hw,_⟩ := h
  have hc := joint_bound (ds := Ico W (2*W)) (pool (r^2)) (pool (s^2))
    (fun d hd => hw.trans_le (mem_Ico.mp hd).1) target
  let f (u : ℕ) := ∑ d ∈ Ico W (2*W), (events (pool (u^2)) d).card
  calc
    _ ≤ (f r * f s)*W^4 := Nat.mul_le_mul_right _ hc
    _ = (f r*W^2)*(f s*W^2) := by ring
    _ ≤ _ := (Nat.mul_le_mul (side_bound hr h₁ hw) (side_bound hs h₂ hw)).trans
        (le_of_eq (by ring))

theorem diag_exp (hj : 0 < J) (hrs : r*s ≤ 16*T^24) (hw : W ≤ J^2*T^23) :
    (r*s)^2*W^6 ≤ 2^56 * J^10 * T^94 * W^4 := by
  have h : J^4 ≤ J^10 := Nat.pow_le_pow_right hj (by decide)
  calc
    _ = (r*s)^2*W^2*W^4 := by ring
    _ ≤ (16*T^24)^2*(J^2*T^23)^2*W^4 := by gcongr
    _ = 2^8*J^4*T^94*W^4 := by ring
    _ ≤ _ := by gcongr <;> norm_num

theorem mixed_exp (ht : 0 < T) (hrs : r*s ≤ 16*T^24) (hr : r ≤ 4*J*T^13)
    (hw : T^19 ≤ 2*W) :
    (r*s)^2*W^3*(3208*J^5*r^5) ≤ 2^56 * J^10 * T^94 * W^4 := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < T^19)
  calc
    _ ≤ (16*T^24)^2*W^3*(3208*J^5*(4*J*T^13)^5)*(2*W) := by gcongr
    _ = (2^8*3208*4^5*2)*J^10*T^94*W^4*T^19 := by ring
    _ ≤ _ := by gcongr; norm_num

theorem off_exp (ht : 0 < T) (hrs : r*s ≤ 16*T^24) (hw : T^19 ≤ 2*W) :
    (r*s)^2*(3208*J^5*r^5)*(3208*J^5*s^5) ≤ 2^56 * J^10 * T^94 * W^4 := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (T^19)^4)
  calc
    _ = 3208^2 * J^10 * (r*s)^7 * (T^19)^4 := by ring
    _ ≤ 3208^2 * J^10 * (16*T^24)^7 * (2*W)^4 := by gcongr
    _ = (3208^2*16^7*2^4) * J^10 * T^92 * W^4 * (T^19)^4 := by ring
    _ ≤ _ := by
      have h : T^92 ≤ T^94 := Nat.pow_le_pow_right ht (by decide)
      gcongr; norm_num

/-- Smooth-case count for one triple of dyadic intervals. -/
theorem box_bound (ht : 0 < T) (hj : 0 < J) (h : Scales T J r s W) :
    (box r s W).card ≤ 2^29 * J^5 * T^47 := by
  have base := box_pre h
  obtain ⟨_,_,_,_,hw,hr,hs,hrs,h₁,h₂⟩ := h
  have hh := diag_exp hj hrs h₂
  have hrr := mixed_exp ht hrs hr h₁
  have hss := mixed_exp ht (show s*r ≤ 16*T^24 by rwa [mul_comm]) hs h₁
  have htt := off_exp (J:=J) ht hrs h₁
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < W^4)
  apply base.trans
  apply le_trans _ (le_of_eq (show 2^56 * J^10 * T^94 * W^4 + 2^56 * J^10 * T^94 * W^4 +
      (2^56 * J^10 * T^94 * W^4 + 2^56 * J^10 * T^94 * W^4) =
      (2^29*J^5*T^47)^2 * W^4 by ring))
  exact le_trans (le_of_eq (by ring)) (Nat.add_le_add (Nat.add_le_add hh hrr) (Nat.add_le_add hss htt))

#print axioms box_bound
end E307.PS

