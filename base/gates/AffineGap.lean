import Affine
open Finset
namespace E307.PS.Gate

variable {x y : Bag × Bag} {A B C P Q S : Bag} {p q d H T J : ℕ} {F : Finset (Bag × Bag)}
variable {k : Frame}

/-! A gap for a signed translation. Removing primes could in principle
    change the sign of a factor. A sufficiently small perturbation cannot. -/
theorem left_mass (hx : Good k J x) :
    (D x.1:ℚ)*slopeR k.g k.i x.1 = (k.u:ℚ)*D x.2 := by
  have he : (k.g:ℚ)*N x.1 = (k.u:ℚ)*D x.2+(k.i:ℚ)*D x.1 := by
    exact_mod_cast hx.2.2.lhs
  rw [← ratio hx.1] at he
  unfold slopeR
  linarith

theorem left_pos (hx : Good k J x) : 0 < slopeR k.g k.i x.1 := by
  have hd := posD' hx.1
  have he := posD' hx.2.1
  have hu := hx.2.2.upos
  apply pos_of_mul_pos_right _ hd.le
  rw [left_mass hx]
  positivity

theorem product_eq (hx : Good k J x) :
    slopeR k.g k.i x.1 * slopeR k.g k.j x.2 = (k.u:ℚ)*k.v := by
  have hb : (D x.2:ℚ)*slopeR k.g k.j x.2 = (k.v:ℚ)*D x.1 := left_mass hx.flip
  apply mul_left_cancel₀ (mul_pos (posD' hx.1) (posD' hx.2.1)).ne'
  rw [mul_mul_mul_comm, left_mass hx,hb]
  ring

theorem strict_gap {a b r s h : ℚ} (_ha : 0 < a) (hb : 0 < b)
    (hr : 0 ≤ r) (hs : 0 < s) (hh : 0 < h) (hh' : 1 ≤ h*(a*b))
    (hm : 2*h*(r*b) < 1) (hn : 2*h*(s*a) < 1) :
    0 < h*(a*b-(a-r)*(b-s)) ∧ h*(a*b-(a-r)*(b-s)) < 1 := by
  have hr' : r < a := by
    apply lt_of_mul_lt_mul_right _ hb.le
    apply lt_of_mul_lt_mul_left _ hh.le
    linarith
  constructor
  · apply mul_pos hh
    have hh' := mul_pos (sub_pos.mpr hr') hs
    linarith [mul_nonneg hr hb.le]
  · linarith [mul_nonneg hh.le (mul_nonneg hr hs.le)]

theorem tail_bound {g : ℕ} {b : ℚ} (hj : 0 < J) (hh : 0 < H)
    (hc : A.card ≤ J) (hl : ∀ p ∈ A, J^2*H < p)
    (hb : 2*(g:ℚ)*b ≤ J) :
    2*(H:ℚ)*(((g:ℚ)*mass A)*b) < 1 := by
  have hs : (J:ℚ)^2 * H * mass A < J := by
    by_cases he : A = ∅
    · simp [he,mass,hj]
    have hn := nonempty_iff_ne_empty.mpr he
    unfold mass
    rw [Finset.mul_sum]
    have hf (i : ℕ) (hi : i ∈ A) : (J:ℚ)^2*H*(1/(i:ℚ)) < 1 := by
      have hi' := hl _ hi
      have hp : 0 < i := (Nat.zero_le _).trans_lt hi'
      field_simp
      exact_mod_cast hi'
    apply (sum_lt_sum (s:=A) (g:=fun _ => (1:ℚ)) (fun i hi => (hf i hi).le)
      (hn.imp (fun i hi => ⟨hi,hf i hi⟩))).trans_le
    rw [sum_const,nsmul_eq_mul,mul_one];exact_mod_cast hc
  have h := mul_le_mul_of_nonneg_right hb
    (show 0 ≤ (J:ℚ)*H*mass A from mul_nonneg (by positivity) (mass_nonneg _))
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α:=ℚ) J)
  linarith

theorem cut_slope {i : ℤ} {g : ℕ} (ht : A ⊆ P) :
    slopeR g i A = slopeR g i P - (g:ℚ)*mass (P \ A) := by
  have he : mass (P \ A)+mass A=mass P := sum_sdiff ht
  unfold slopeR
  rw [← he];ring

theorem integral_part (ha : Primes A) (g : ℕ) (i : ℤ) :
    (D A:ℚ)*slopeR g i A = (((g:ℤ)*N A-i*D A : ℤ):ℚ) := by
  unfold slopeR
  push_cast
  rw [← ratio ha];ring

set_option maxHeartbeats 600000

theorem gap_core (hx : Good k J x) (hj : 0 < J) (ha : A ⊆ x.1) (hb : B ⊆ x.2)
    (hne : (x.2 \ B).Nonempty)
    (h₁ : ∀ p ∈ x.1 \ A, J^2*(D A * D B) < p)
    (h₂ : ∀ p ∈ x.2 \ B, J^2*(D A * D B) < p) : False := by
  let m := D A*D B
  have hA := hx.1.sub ha
  have hB := hx.2.1.sub hb
  have hm : 0 < m := Nat.mul_pos (posD hA) (posD hB)
  have hm' : 0 < (m:ℚ) := by exact_mod_cast hm
  have hh := hx.2.2
  have t₁ := tail_bound hj hm ((card_le_card sdiff_subset).trans hh.card₁) h₁ hh.scale₂
  have t₂ := tail_bound hj hm ((card_le_card sdiff_subset).trans hh.card₂) h₂ hh.scale₁
  have nn := mul_nonneg (Nat.cast_nonneg (α:=ℚ) k.g) (mass_nonneg (x.1 \ A))
  have pp : 0 < (k.g:ℚ)*mass (x.2 \ B) := by
    apply mul_pos (by exact_mod_cast hh.gpos)
    apply sum_pos _ hne
    intro i hi
    have hp := (hx.2.1 i (mem_sdiff.mp hi).1).pos
    positivity
  have hh' : 1 ≤ (m:ℚ)*(slopeR k.g k.i x.1*slopeR k.g k.j x.2) := by
    rw [product_eq hx]
    exact_mod_cast (Nat.mul_pos hm (Nat.mul_pos hh.upos hh.vpos))
  obtain ⟨hl,hu⟩ := strict_gap (left_pos hx) (left_pos hx.flip) nn pp hm' hh' t₁ t₂
  let z := (m:ℤ)*(k.u*k.v:ℤ) - ((k.g:ℤ)*N A-k.i*D A)*((k.g:ℤ)*N B-k.j*D B)
  have he : (m:ℚ)*(slopeR k.g k.i x.1*slopeR k.g k.j x.2 -
      (slopeR k.g k.i x.1 - (k.g:ℚ)*mass (x.1 \ A))*
      (slopeR k.g k.j x.2 - (k.g:ℚ)*mass (x.2 \ B))) = (z:ℚ) := by
    rw [←cut_slope ha,←cut_slope hb, product_eq hx, mul_sub]
    unfold z
    rw [Int.cast_sub,Int.cast_mul, Int.cast_mul, Int.cast_natCast,Int.cast_natCast,
      Int.cast_natCast, Int.cast_mul,←integral_part hA,←integral_part hB]
    unfold m
    rw [Nat.cast_mul];ring
  change 0 < (m:ℚ)*(slopeR k.g k.i x.1*slopeR k.g k.j x.2 -
      (slopeR k.g k.i x.1 - (k.g:ℚ)*mass (x.1 \ A))*
      (slopeR k.g k.j x.2 - (k.g:ℚ)*mass (x.2 \ B))) at hl
  have zl : (0:ℤ)<z := by exact_mod_cast (hl.trans_eq he)
  have zu : z<(1:ℤ) := by exact_mod_cast (he.symm.trans_lt hu)
  omega

theorem prime_bound (hx : Good k J x) (ht : 1 < T) (hj : 0 < J)
    (hb : T ≤ D x.2)
    (hn : ¬ Bridge x T) (hm : ¬ Bridge x.swap T) (hp : p ∈ x.1) :
    p ≤ J^2*T^4 := by
  by_contra! h
  have h₁ : T^3 ≤ p := by
    calc
      _ ≤ T^4 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ _ := (Nat.le_mul_of_pos_left _ (Nat.pow_pos hj)).trans h.le
  have h₂ := core_small hn ht hp h₁
  obtain ⟨q,hq,hq'⟩ : ∃ q ∈ x.2, T ≤ q := by
    by_contra! he
    have e : core x.2 T = x.2 := filter_eq_self.mpr he
    rw [e] at h₂; omega
  have h₃ : J^2*T^3 < q := by
    apply Nat.lt_of_mul_lt_mul_right (a := T)
    rw [mul_assoc,← pow_succ]
    exact h.trans (singles hn hp hq hq')
  have h₄ : T^3 ≤ q := (Nat.le_mul_of_pos_left _ (Nat.pow_pos hj)).trans h₃.le
  have h₅ : D (core x.1 T) < T := core_small hm ht hq h₄
  let A := core x.1 T
  let B := core x.2 T
  have hu : D A * D B ≤ T^2 := by rw [sq];exact Nat.mul_le_mul h₅.le h₂.le
  have hne : (x.2 \ B).Nonempty :=
    ⟨q,mem_sdiff.mpr ⟨hq,fun hh => hq'.not_gt (mem_filter.mp hh).2⟩⟩
  apply gap_core (A:=A) (B:=B) hx hj (filter_subset _ _) (filter_subset _ _) hne
  · intro i hi
    obtain ⟨hi,ho⟩ := mem_sdiff.mp hi
    have hi' : T ≤ i := le_of_not_gt (fun hl => ho (mem_filter.mpr ⟨hi,hl⟩))
    refine lt_of_le_of_lt (Nat.mul_le_mul_left (J^2) hu) ?_
    apply Nat.lt_of_mul_lt_mul_right (a := T)
    rw [mul_assoc,← pow_succ]
    exact h₃.trans (singles hm hq hi hi')
  · intro i hi
    obtain ⟨hi,ho⟩ := mem_sdiff.mp hi
    have hi' : T ≤ i := le_of_not_gt (fun hl => ho (mem_filter.mpr ⟨hi,hl⟩))
    refine lt_of_le_of_lt (Nat.mul_le_mul_left (J^2) hu) ?_
    apply Nat.lt_of_mul_lt_mul_right (a := T)
    rw [mul_assoc,← pow_succ]
    have h' : J^2*T^3 ≤ p := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
        (by omega : 0 < T) (by decide : 3 ≤ 4))).trans h.le
    exact h'.trans_lt (singles hn hp hi hi')

#print axioms prime_bound
end E307.PS.Gate


