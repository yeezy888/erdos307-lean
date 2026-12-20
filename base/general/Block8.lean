import Signs

open Finset
open scoped NumberTheorySymbols
namespace E307.Splice
variable {A B : Bag} {q m d a b h : ℕ}


theorem twice_diff (ha : a % 2 = 1) (hb : b % 2 = 1) :
    2 * ((a : R) - 1) * ((b : R) - 1) = 0 := by
  obtain ⟨x,hx⟩ := Nat.odd_iff.mpr ha
  obtain ⟨y,hy⟩ := Nat.odd_iff.mpr hb
  rw [hx,hy]; push_cast; grind

private theorem calcA (q m u n e w t : R) (hu : u + 2 = (q+2)*m)
    (hn : n + q = q*m + e*u)
    (hq2 : q^2 = 1) (hm2 : m^2 = 1) (hu2 : u^2 = 1)
    (hm4 : 4*m = 4) (hw : 1 + 3*q + w = t-1) :
    1 + u*(n-1) + (2*(u-1) + (q+2-1)*(u-1) + (2*(q+2-1)+w)) =
    t-1+e := by
  calc
    _ = q + u * (q*m + 2) + w + e := by linear_combination u*hn+e*hu2
    _ = _ := by linear_combination (q*m+2)*hu + q*(q+2)*hm2 + hq2 + hm4 + hw

private theorem calcB (q m v n e w t : R) (hv : v = (q+2)*m+2)
    (hn : n + e*v = q*(m+1))
    (hq2 : q^2 = 1) (hm2 : m^2 = 1) (hv2 : v^2 = 1)
    (hd : 2*(q-1)*(m-1) = 0) (hw : 1 + 3*q + w = t-1) :
    1 + v*(n-1) + ((q+2-1)*(v-1)+w) =
    t+1-e := by
  calc
    _ = -q + v*(q*m+2*q) + w - e := by linear_combination v*hn-e*hv2
    _ = _ := by
      have h8 : (8:R) = 0 := by decide
      linear_combination (q*m+2*q)*hv + q*(q+2)*hm2 + (1+2*m)*hq2 - hd + hw + q*m*h8

/-- Count for the minus block. An arbitrary integral shift e is allowed here. -/
theorem countA {e : ℕ} (hA : Primes A) (hq : q % 2 = 1) (hm : m % 2 = 1)
    (hu : D A + 2 = (q+2)*m) (hn : N A + q = q*m + e*D A) :
    (A.card : R) = eps q - 1 + (e : R) := by
  have hh : (q+2) % 2 = 1 := by omega
  have hu2 : D A % 2 = 1 := by
    have h := hu
    apply_fun (· % 2) at h
    rw [Nat.mul_mod,hh,hm] at h; omega
  have hcu := offTwo hh (Or.inl hu)
  have hqu : q.Coprime (D A) := by
    have h₁ := Nat.gcd_dvd_left q (D A)
    have h₂ := Nat.gcd_dvd_right q (D A)
    have h₃ : q.gcd (D A) ∣ N A + q := by
      rw [hn]; exact dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_right h₂ _)
    exact Nat.dvd_one.mp (by
      have hd := Nat.dvd_gcd h₂ ((Nat.dvd_add_left h₁).mp h₃)
      rwa [(reduced hA).gcd_eq_one] at hd)
  have hj : ((q+2 : ℕ) : ℤ) * N A ≡ -1 * (q : ℤ)^2 [ZMOD (D A : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-((q:ℤ) + (e:ℤ)*(q+2)), ?_⟩
    have hu' := congrArg (Nat.cast : ℕ → ℤ) hu
    have hn' := congrArg (Nat.cast : ℕ → ℤ) hn
    push_cast at hu' hn' ⊢
    linear_combination (q : ℤ) * hu' - ((q : ℤ) + 2) * hn'
  have ha : signMark (D A) (q+2) = mark J(-2 | q+2) := by
    have he : (D A : ℤ) ≡ -2 [ZMOD ((q+2:ℕ):ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨-(m:ℤ), ?_⟩
      have h := congrArg (Nat.cast : ℕ → ℤ) hu
      push_cast at h ⊢; linarith
    unfold signMark
    rw [jacobiSym.mod_left' he]
  rw [count8 hA hu2, mark_switch hh hu2 hcu (reduced hA).symm hqu _ hj,
    ha, mark_neg1 hu2, mark_neg2 hh]
  have hu' := cast_eq hu
  have hn' := cast_eq hn
  push_cast at hu' hn' ⊢
  exact calcA _ _ _ _ _ _ _ hu' hn' (odd_sq hq) (odd_sq hm) (odd_sq hu2)
        (four_eq hm) (two_shift hq)

/-- Count for the plus block. -/
theorem countB {e : ℕ} (hB : Primes B) (hq : q % 2 = 1) (hm : m % 2 = 1)
    (hv : D B = (q+2)*m+2) (hn : N B + e*D B = q*(m+1)) :
    (B.card : R) = eps q + 1 - (e : R) := by
  have hh : (q+2) % 2 = 1 := by omega
  have hv2 : D B % 2 = 1 := by
    have h := hv
    apply_fun (· % 2) at h
    rw [Nat.add_mod,Nat.mul_mod,hh,hm] at h; omega
  have hcv := offTwo hh (Or.inr hv)
  have hqv : q.Coprime (D B) := by
    have h₁ := Nat.gcd_dvd_left q (D B)
    have h₂ := Nat.gcd_dvd_right q (D B)
    have h₃ : q.gcd (D B) ∣ N B + e*D B := by rw [hn]; exact dvd_mul_of_dvd_left h₁ _
    exact Nat.dvd_one.mp (by
      have hd := Nat.dvd_gcd h₂ ((Nat.dvd_add_left (dvd_mul_of_dvd_right h₂ e)).mp h₃)
      rwa [(reduced hB).gcd_eq_one] at hd)
  have hj : ((q+2 : ℕ) : ℤ) * N B ≡ 1 * (q : ℤ)^2 [ZMOD (D B : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨(e:ℤ)*(q+2)-(q:ℤ), ?_⟩
    have hv' := congrArg (Nat.cast : ℕ → ℤ) hv
    have hn' := congrArg (Nat.cast : ℕ → ℤ) hn
    push_cast at hv' hn' ⊢
    linear_combination (q : ℤ) * hv' - ((q : ℤ) + 2) * hn'
  have hb : signMark (D B) (q+2) = mark J(2 | q+2) := by
    have he : (D B : ℤ) ≡ 2 [ZMOD ((q+2:ℕ):ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨-(m:ℤ), ?_⟩
      rw [hv]; push_cast; ring
    unfold signMark
    rw [jacobiSym.mod_left' he]
  rw [count8 hB hv2, mark_switch hh hv2 hcv (reduced hB).symm hqv _ hj,
      hb, jacobiSym.one_left, show mark 1 = 0 by decide, zero_add]
  have hv' := cast_eq hv
  have hn' := cast_eq hn
  push_cast at hv' hn' ⊢
  exact calcB _ _ _ _ _ _ _ hv' hn' (odd_sq hq) (odd_sq hm) (odd_sq hv2)
        (twice_diff hq hm) (two_shift hq)

#print axioms countA
#print axioms countB
end E307.Splice

