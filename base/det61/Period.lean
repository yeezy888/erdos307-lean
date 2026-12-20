import Radius
open Finset
namespace E307.Det
set_option maxHeartbeats 2000000

theorem allN_sound {p : ℕ → Bool} {n : ℕ} (h : allN p n = true) :
    ∀ i ≤ n, p i = true := by
  induction n with
  | zero =>
    intro i hi
    rw [Nat.eq_zero_of_le_zero hi]
    exact h
  | succ n ih =>
    rw [allN, Bool.and_eq_true] at h
    intro i hi
    by_cases he : i = n+1
    · rw [he]; exact h.1
    · exact ih h.2 i (by omega)

theorem period_sound {C G w d : ℕ} (h : checkPeriod C G w d = true)
    {g : ℕ} (hg : 0 < g) (hu : g ≤ G) (hd : g ∣ C) (hm : g%w = d) : False := by
  have he := allN_sound h (g/w) (Nat.div_le_div_right hu)
  rw [← hm, mul_comm, Nat.div_add_mod] at he
  simp only [filterFactor,Bool.or_eq_true,Nat.ble_eq,Nat.blt_eq,Nat.mod_eq_zero_of_dvd hd] at he
  omega

theorem residue_sound {C G w v i g : ℕ} (hw : 1 < w)
    (h : checkResidue C G w v i = true) (hg : 0 < g) (hu : g ≤ G) (hd : g ∣ C)
    (he : g ≡ i*v [MOD w] ∨ g+i*v ≡ 0 [MOD w]) : False := by
  simp only [checkResidue,Bool.and_eq_true] at h
  rcases he with he | he
  · exact period_sound h.1 hg hu hd he
  · apply period_sound h.2 hg hu hd
    have hc : w-i*v%w+i*v ≡ 0 [MOD w] := by
      apply ((residue (i*v) w).add_left _).trans
      rw [Nat.sub_add_cancel (Nat.mod_lt _ (show 0 < w by omega)).le]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl w)
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (he.trans hc.symm)

lemma invert {g b w v y : ℕ} (hw : 1 < w) (hv : b*v%w = 1) :
    g ≡ err (g*b) (w*y)*v [MOD w] ∨ g+err (g*b) (w*y)*v ≡ 0 [MOD w] := by
  have hb : b*v ≡ 1 [MOD w] := by
    change b*v%w = 1%w
    rw [hv,Nat.mod_eq_of_lt hw]
  have hg : g*b*v ≡ g [MOD w] := by
    simpa only [mul_assoc,mul_one] using hb.mul_left g
  have hy : w*y*v ≡ 0 [MOD w] := Nat.modEq_zero_iff_dvd.mpr (by rw [mul_assoc]; exact dvd_mul_right _ _)
  by_cases he : g*b ≤ w*y
  · right
    have hi : (g*b+err (g*b) (w*y))*v ≡ 0 [MOD w] := by
      rw [show g*b+err (g*b) (w*y) = w*y by unfold err; omega]
      exact hy
    rw [add_mul] at hi
    exact (hg.symm.add_right _).trans hi
  · left
    have hi : g*b*v ≡ err (g*b) (w*y)*v+w*y*v [MOD w] := by
      rw [← add_mul, show err (g*b) (w*y)+w*y = g*b by unfold err; omega]
    have hm := (hg.symm.trans hi).trans (hy.add_left _)
    rwa [add_zero] at hm

lemma err_control {x y u v l t : ℕ} (h : err x y ≤ l) (h' : err y u ≤ t)
    (hv : v = x) : err v u ≤ l+t := by
  unfold err at *
  omega

lemma err_mul (c x y : ℕ) : err (c*x) (c*y) = c * err x y := by
  unfold err
  rw [mul_add,Nat.mul_sub,Nat.mul_sub]

theorem proximity {g M V y w b G E : ℕ} (hM : 0 < M)
    (hg : g ≤ G) (he : err (g*V) (M*y) ≤ E) :
    err (g*b) (w*y) ≤ (G*err (w*V) (b*M)+E*w)/M := by
  apply (Nat.le_div_iff_mul_le hM).mpr
  rw [mul_comm _ M, ← err_mul, show M*(g*b)=g*(b*M) by ring,
      show M*(w*y)=w*(M*y) by ring, mul_comm E w]
  apply err_control (y := g*(w*V)) _ _ rfl
  · rw [err_mul, show err (b*M) (w*V) = err (w*V) (b*M) by unfold err; omega]
    exact Nat.mul_le_mul_right _ hg
  · rw [show g*(w*V) = w*(g*V) by ring,err_mul]
    exact Nat.mul_le_mul_left _ he

theorem row_sound {C V G E w v : ℕ} (hc : 0 < C)
    (h : row C V G E w v = true) {g : ℕ} (hg : 0 < g) (hu : g ≤ G) (hd : g ∣ C)
    {y : ℕ} (he : err (g*V) (2*C*y) ≤ E) : False := by
  simp only [row,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at h
  have ht := proximity (b := (V*w+C)/(2*C)) (w := w) (by omega) hu he
  apply residue_sound h.1.1 (allN_sound h.2 _ ht) hg hu hd
  exact invert h.1.1 h.1.2

end E307.Det

