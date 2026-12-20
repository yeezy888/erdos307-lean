import Approx

/-! A separation estimate for the rational slope of a block of a partition.
    No hypothesis about the sign of the certificate error is needed. -/
namespace E307.CF
open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
set_option exponentiation.threshold 4096

theorem gap {s A B c b g R k l : ℚ} (hs : 2 ≤ s) (ha : 0 < A) (hab : A < B)
    (hb : 0 < b) (hc : c ≤ b) (hgb : g ≤ b)
    (hne : c*B + 1 ≤ b*A ∨ b*A + 1 ≤ c*B)
    (hl : B*B ≤ l*(B-A)) (hk : 2*b ≤ k)
    (hu : k*(A*A+B*B-s*A*B) ≤ B-A) (hd : k*(s*A*B-(A*A+B*B)) ≤ B-A)
    (hr : 0 < R) (he : b*b+c*c-s*c*b = R) :
    g ≤ 2*l*R := by
  have hB := ha.trans hab
  have hx := sub_pos.mpr hab
  let E := A*A+B*B-s*A*B
  have aux : ∀ w : ℚ, k*w ≤ B-A → 2*b*b*w ≤ b*(B-A) := by
    intro w hw
    have hle : 2*b*w ≤ B-A := by
      rcases le_total w 0 with h|h
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans hx.le
      · exact (mul_le_mul_of_nonneg_right hk h).trans hw
    linarith only [mul_le_mul_of_nonneg_left hle hb.le]
  have h1 := aux E hu
  have h2 := aux _ hd
  let W := (s*B-A)*b-c*B
  have hw : b*(B-A) ≤ W := by
    unfold W
    linarith only [mul_le_mul_of_nonneg_right hc hB.le,
      mul_le_mul_of_nonneg_right hs (mul_nonneg hB.le hb.le)]
  have hw0 : 0 ≤ W := (mul_pos hb hx).le.trans hw
  have hi : (b*A-c*B)*W = R*(B*B)-E*(b*b) := by
    unfold W E
    rw [← he]
    ring
  have hlower : b*(B-A) ≤ 2*R*(B*B) := by
    rcases hne with h|h
    · have hh := mul_le_mul_of_nonneg_right h hw0
      have he' : 2*b*b*(-E) ≤ b*(B-A) := by unfold E; linarith only [h2]
      linarith only [hi,he',hw,hh]
    · have hh := mul_le_mul_of_nonneg_right h hw0
      linarith only [hi,h1,hw,hh,mul_pos hr (mul_pos hB hB)]
  apply (mul_le_mul_iff_left₀ hx).mp
  linarith only [hlower, mul_le_mul_of_nonneg_left hl hr.le,
    mul_le_mul_of_nonneg_right hgb hx.le]

theorem orient {a g A B : ℕ} (hd : g ∣ Z) (hg : 0 < g) (hga : 5*a ≤ 6*g)
    (hsmall : g ≤ 2*10^54)
    (hA : (Z*A)%B ≠ 0) (hB : (Z*B)%A ≠ 0) :
    ∃ b c : ℕ, 0 < b ∧ c ≤ b ∧ g ≤ b ∧ 2*b ≤ K ∧
      (c*B + 1 ≤ b*A ∨ b*A + 1 ≤ c*B) ∧ (b = g ∧ c = a ∨ b = a ∧ c = g) := by
  rcases le_total a g with h|h
  · refine ⟨g,a,hg,h,le_rfl,by unfold K; omega,?_,Or.inl ⟨rfl,rfl⟩⟩
    have hn : a*B ≠ g*A := by
      intro e
      apply hA
      apply Nat.mod_eq_zero_of_dvd
      exact dvd_trans (show B ∣ g*A by rw [← e]; exact dvd_mul_left _ _) (mul_dvd_mul hd (dvd_refl _))
    omega
  · refine ⟨a,g,hg.trans_le h,h,h,by unfold K; omega,?_,Or.inr ⟨rfl,rfl⟩⟩
    have hn : g*B ≠ a*A := by
      intro e
      apply hB
      apply Nat.mod_eq_zero_of_dvd
      exact dvd_trans (show A ∣ g*B by rw [e]; exact dvd_mul_left _ _) (mul_dvd_mul hd (dvd_refl _))
    omega

theorem zpos : 0 < Z := by decide +kernel

theorem forced {m A B a g u : ℕ} {x y : ℚ}
    (gate : Gate m A B) (he : (Z : ℚ)*(x+y) = m)
    (hd : g ∣ Z) (hg : 0 < g) (hga : 5*a ≤ 6*g) (hsmall : g ≤ 2*10^54)
    (hax : (g : ℚ)*x = a)
    (hpos : 0 < 1-x*y) (hcap : (1-x*y)*u ≤ 12/5) :
    u ≤ 3*10^59*g := by
  obtain ⟨hs,hA,hab,hl,hu,hdn,ha,hB⟩ := gate
  obtain ⟨b,c,hb,hc,hgb,hk,hne,hor⟩ := orient hd hg hga hsmall ha hB
  have hz : (0 : ℚ) < Z := by exact_mod_cast zpos
  have h1 : 2 ≤ x+y := by
    apply (mul_le_mul_iff_right₀ hz).mp
    rw [he,mul_comm]
    exact_mod_cast hs
  have h2 : (A : ℚ) < B := by exact_mod_cast hab
  have h3 : (B : ℚ)*B ≤ (L : ℚ)*((B : ℚ)-A) := by
    rw [← Nat.cast_sub hab.le]
    exact_mod_cast hl
  have h4 : (K : ℚ)*((A : ℚ)*A+B*(B : ℚ)-(x+y)*A*B) ≤ (B : ℚ)-A := by
    have h : (K : ℚ)*(Z*((A : ℚ)*A+B*(B : ℚ))) ≤ K*(m*(A : ℚ)*B)+Z*((B : ℚ)-A) := by
      rw [← Nat.cast_sub hab.le]
      exact_mod_cast hu
    rw [← he] at h
    apply (mul_le_mul_iff_right₀ hz).mp
    linarith only [h]
  have h5 : (K : ℚ)*((x+y)*A*B-((A : ℚ)*A+B*(B : ℚ))) ≤ (B : ℚ)-A := by
    have h : (K : ℚ)*(m*(A : ℚ)*B) ≤ K*(Z*((A : ℚ)*A+B*(B : ℚ)))+Z*((B : ℚ)-A) := by
      rw [← Nat.cast_sub hab.le]
      exact_mod_cast hdn
    rw [← he] at h
    apply (mul_le_mul_iff_right₀ hz).mp
    linarith only [h]
  have hg' : (0 : ℚ) < g := by exact_mod_cast hg
  have h6 : (b : ℚ)*b+c*(c : ℚ)-(x+y)*c*b = (g : ℚ)*g*(1-x*y) := by
    rcases hor with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [← hax] <;> ring
  have h7 := gap (g := (g : ℚ)) (b := (b : ℚ)) (c := (c : ℚ))
    h1 (by exact_mod_cast hA) h2 (by exact_mod_cast hb) (by exact_mod_cast hc)
    (by exact_mod_cast hgb) (by exact_mod_cast hne) h3 (by exact_mod_cast hk) h4 h5
    (mul_pos (mul_pos hg' hg') hpos) h6
  have h8 : (1 : ℚ) ≤ 2*L*g*(1-x*y) := by
    apply (mul_le_mul_iff_right₀ hg').mp
    linarith only [h7]
  have h9 := mul_le_mul_of_nonneg_right h8 (Nat.cast_nonneg (α := ℚ) u)
  have h10 := mul_le_mul_of_nonneg_left hcap (show (0 : ℚ) ≤ 2*L*g by positivity)
  unfold L at h9 h10
  push_cast at h9 h10
  exact_mod_cast (show (u : ℚ) ≤ 3*10^59*g by linarith only [h9,h10,hg'])
end E307.CF
