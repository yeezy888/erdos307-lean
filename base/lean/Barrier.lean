import Tables

/-! A pair of one-sided rational approximations can control an unknown
    largest denominator. This module has no primality assumption on the
    reference set. -/
namespace E307
open Finset

def Clears (s w : ℚ) (t : ℕ) : Prop := ∃ j : ℤ, (t : ℚ) * (s - w) = (j : ℚ)

theorem Clears.extend {s w : ℚ} {t z : ℕ} (h : Clears s w t) (hz : 0 < z) :
    Clears s (w + 1 / (z : ℚ)) (t*z) := by
  obtain ⟨j, hj⟩ := h
  refine ⟨(z : ℤ)*j - t, ?_⟩
  have hz' : (0 : ℚ) < z := by exact_mod_cast hz
  push_cast
  rw [← hj]
  field_simp
  ring

private theorem ratio_pos {A : Bag} (h : ∀ a ∈ A, 0 < a) : (D A : ℚ) * mass A = N A := by
  unfold mass N
  rw [Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have h0 : (0 : ℚ) < a := by exact_mod_cast h a ha
  rw [mul_one_div, div_eq_iff h0.ne']
  exact_mod_cast (splitD ha).symm

theorem clear_sdiff {A B : Bag} (ha : ∀ a ∈ A, 0 < a) (hb : ∀ b ∈ B, 0 < b) :
    Clears (mass A) (mass B) (D (A \ B) * D (B \ A)) := by
  have h1 := partsMass A B
  have h2 := partsMass B A
  rw [inter_comm B A] at h2
  have h3 : mass A - mass B = mass (A \ B) - mass (B \ A) := by linarith
  have e1 := ratio_pos (A := A \ B) (fun p hp => ha p (mem_sdiff.mp hp).1)
  have e2 := ratio_pos (A := B \ A) (fun p hp => hb p (mem_sdiff.mp hp).1)
  refine ⟨(D (B \ A) : ℤ) * N (A \ B) - (D (A \ B) : ℤ) * N (B \ A), ?_⟩
  push_cast
  rw [h3, ← e1, ← e2]
  ring

theorem prod_balance (A B : Bag) :
    D A * (D (A \ B) * D (B \ A)) = D B * D (A \ B)^2 := by
  have h1 := partsD A B
  have h2 := partsD B A
  rw [inter_comm B A] at h2
  rw [← h1, ← h2]
  ring

/-- For an approximation just below 5s−6, clearing the difference s−w
    makes the positive quantity t(δ+c(6−5w)) an integer. -/
theorem barrier {s w : ℚ} {t scale cap : ℕ} (app : Upper s scale cap)
    (clr : Clears s w t) (ht : 0 < t) (hs : 2*t ≤ scale) (hw : 0 < 6 - 5*w) :
    1 ≤ 2 * (cap : ℚ) * t * (6 - 5*w) := by
  obtain ⟨c,k,hc,hl,hu⟩ := app
  obtain ⟨j,hj⟩ := clr
  let i : ℤ := 5*(c : ℤ)*j - (t : ℤ)*k
  let δ := (c : ℚ) * (5*s - 6) - k
  have ht' : (0 : ℚ) < t := by exact_mod_cast ht
  have hd : 0 < δ := hl
  have hi : (i : ℚ) = (t : ℚ) * (δ + c*(6 - 5*w)) := by
    unfold i δ
    push_cast
    rw [← hj]
    ring
  have hi0 : (0 : ℚ) < i := by
    rw [hi]
    exact mul_pos ht' (add_pos_of_pos_of_nonneg hd (mul_nonneg (by positivity) hw.le))
  have hi1 : (1 : ℚ) ≤ i := by
    have hh : 0 < i := by exact_mod_cast hi0
    exact_mod_cast (show 1 ≤ i by omega)
  have hs' : 2 * (t : ℚ) ≤ scale := by exact_mod_cast hs
  have hscale : (0 : ℚ) < scale := by linarith
  have hδ : 2 * (t : ℚ) * δ ≤ 1 := by
    have h := (le_div_iff₀ hscale).mp hu
    exact (show 2 * (t : ℚ) * δ ≤ δ * scale by
      rw [mul_comm δ]
      exact mul_le_mul_of_nonneg_right hs' hd.le).trans h
  have hc' : (c : ℚ) ≤ cap := by exact_mod_cast hc
  have hg := mul_le_mul_of_nonneg_right hc' (mul_pos ht' hw).le
  linarith only [hi,hi1,hδ,hg]

theorem first_step {s w : ℚ} {t scale cap z : ℕ} (app : Upper s scale cap)
    (clr : Clears s w t) (ht : 0 < t) (hs : 2*t ≤ scale) (hz : 0 < z)
    (hw : 0 < 6 - 5*w) (hlim : (6 - 5*w) * (z : ℚ) ≤ 41) :
    z ≤ 82 * cap * t := by
  have a := barrier app clr ht hs hw
  have hz' : (0 : ℚ) < z := by exact_mod_cast hz
  have h1 := mul_le_mul_of_nonneg_right a hz'.le
  have h2 := mul_le_mul_of_nonneg_left hlim (show 0 ≤ 2 * (cap : ℚ) * t by positivity)
  have hz'' : (z : ℚ) ≤ 82 * (cap : ℚ) * t := by linarith only [h1,h2]
  exact_mod_cast hz''

theorem last_step {s v : ℚ} {t scale cap z d : ℕ} (app : Upper s scale cap)
    (clr : Clears s v (t*z)) (ht : 0 < t) (hs : 2*(t*z) ≤ scale) (hz : 0 < z)
    (hv : 0 < 6 - 5*v) (he : (6 - 5*v) * ((d : ℚ) * z) = 36) :
    d ≤ 72 * cap * t := by
  have a := barrier app clr (Nat.mul_pos ht hz) hs hv
  rw [Nat.cast_mul] at a
  have h1 := mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α := ℚ) d)
  have h2 := congrArg (fun x : ℚ => 2 * (cap : ℚ) * t * x) he
  have hd' : (d : ℚ) ≤ 72 * (cap : ℚ) * t := by linarith only [h1,h2]
  exact_mod_cast hd'

end E307
