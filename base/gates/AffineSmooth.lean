import AffineBox
open Finset
namespace E307.PS.Gate

variable {x y : Bag × Bag} {A B C P Q S : Bag} {p q d H T J : ℕ} {F : Finset (Bag × Bag)}
variable {k : Frame}

def Limited (k : Frame) (J : ℕ) (x : Bag × Bag) (T : ℕ) :=
  Good k J x ∧ D x.1 ≤ T^48 ∧ D x.2 ≤ T^48

theorem Limited.flip (hx : Limited k J x T) : Limited k.flip J x.swap T :=
  ⟨hx.1.flip,hx.2.2,hx.2.1⟩

def Calm (k : Frame) (J : ℕ) (x : Bag × Bag) (T : ℕ) :=
  Limited k J x T ∧ T^19 ≤ D x.1 ∧ T^19 ≤ D x.2 ∧ ¬ Bridge x T ∧ ¬ Bridge x.swap T

theorem Calm.flip (hx : Calm k J x T) : Calm k.flip J x.swap T :=
  ⟨hx.1.flip,hx.2.2.1,hx.2.1,hx.2.2.2.2,hx.2.2.2.1⟩

theorem factor_limit (hx : Calm k J x T) (ht : 1 < T) (hj : 0 < J)
    (_hu : T^48 ≤ 2^J) : ∀ p ∈ x.1, p ≤ J^2*T^4 := by
  obtain ⟨⟨hs,_,_⟩,_,hb,hn,hm⟩ := hx
  have h₀ : T ≤ T^19 := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (by omega : 0 < T) (by decide : 1 ≤ 19))
  exact fun _ hp => prime_bound hs ht hj (h₀.trans hb) hn hm hp

theorem find_affine (hx : Calm k J x T) (ht : 1 < T) (hj : 0 < J)
    (hu : 16*T^48 ≤ 2^J) :
    ∃ i ∈ dyadic J, ∃ j ∈ dyadic J, ∃ l ∈ dyadic J,
      Scales T J (radius i) (radius j) (2^l) ∧ Encoded k x (radius i) (radius j) (2^l) := by
  have h₀ : T^48 ≤ 2^J := (Nat.le_mul_of_pos_left _ (by decide : 0 < 16)).trans hu
  obtain ⟨A,ha,h₁,h₂⟩ := split_side ht hj hx.1.2.1 (factor_limit hx ht hj h₀)
  obtain ⟨B,hb,h₃,h₄⟩ := first_crossing (one_lt_pow₀ ht (by decide : 19 ≠ 0))
    hx.2.2.1 (factor_limit hx.flip ht hj h₀)
  have hP := hx.1.1.1
  have hQ := hx.1.1.2.1
  have hA := posD (hP.sub ha)
  have hA' := posD (hP.sub (sdiff_subset : x.1 \ A ⊆ x.1))
  have hB := posD (hQ.sub hb)
  have hab : D A * D (x.1 \ A) ≤ T^48 := by rw [← split_prod ha];exact hx.1.2.1
  have ha₁ := (Nat.le_mul_of_pos_right _ hA').trans hab
  have ha₂ := (Nat.le_mul_of_pos_left _ hA).trans hab
  have hb₁ : D B ≤ T^48 := by
    exact (Nat.le_of_dvd (posD hQ) ⟨_,split_prod hb⟩).trans hx.1.2.2
  obtain ⟨i,hi,hi₁,hi₂,hi₃⟩ := square_scale hA (ha₁.trans h₀)
  obtain ⟨j,hj',hj₁,hj₂,hj₃⟩ := square_scale hA' (ha₂.trans h₀)
  obtain ⟨k,hk,hk₁,hk₂⟩ := dyadic_scale hB (hb₁.trans h₀)
  refine ⟨i,hi,j,hj',k,hk,?_,encode hx.1.1 ha hb hi₂ hj₂ hk₁ hk₂⟩
  exact ⟨hi₁,hj₁,hi₃.trans ((Nat.mul_le_mul_left 16 ha₁).trans hu),
    hj₃.trans ((Nat.mul_le_mul_left 16 ha₂).trans hu), Nat.two_pow_pos _,
    upper_radius hi₃ h₁,upper_radius hj₃ h₂,upper_product hi₃ hj₃ hab,
    h₃.trans hk₂.le,hk₁.trans (h₄.trans (le_of_eq (by ring)))⟩

theorem calm_count (ht : 1 < T) (hj : 0 < J) (hu : 16*T^48 ≤ 2^J)
    (hf : ∀ x ∈ F, Calm k J x T) :
    F.card ≤ (J+1)^3 * (2^29 * J^5 * T^47) := by
  classical
  let f (z : ℕ × ℕ × ℕ) := F.filter (fun x =>
    Scales T J (radius z.1) (radius z.2.1) (2^z.2.2) ∧
    Encoded k x (radius z.1) (radius z.2.1) (2^z.2.2))
  let t := (dyadic J) ×ˢ ((dyadic J) ×ˢ (dyadic J))
  have hc : t.card = (J+1)^3 := by simp [t,dyadic];ring
  rw [← hc]
  apply cover_count (f := f)
  · intro x hx
    obtain ⟨i,hi,j,hj',k,hk,hh⟩ := find_affine (hf x hx) ht hj hu
    exact ⟨(i,j,k),mem_product.mpr ⟨hi,mem_product.mpr ⟨hj',hk⟩⟩,mem_filter.mpr ⟨hx,hh⟩⟩
  · intro z _
    rcases (f z).eq_empty_or_nonempty with hz | ⟨x,hx⟩
    · simp [hz]
    have hs := (mem_filter.mp hx).2.1
    apply le_trans _ (aff_bound k (by omega : 0 < T) hj hs)
    exact encoded_le (J:=J) (k:=k) (fun y hy => ⟨(hf y (mem_filter.mp hy).1).1.1,(mem_filter.mp hy).2.2⟩)

#print axioms calm_count
end E307.PS.Gate

