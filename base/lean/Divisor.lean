import Three
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Factorial.Basic

/-! Extract a small prime from a prescribed (possibly very large) divisor.
    No factorization of R or of the complementary factor is assumed. -/
namespace E307
open Finset
set_option maxHeartbeats 2000000

theorem partitionN {Q T : Bag} (hq : Primes Q) (ht : T ⊆ Q) :
    N Q = D (Q \ T) * N T + D T * N (Q \ T) := by
  have h1 := partsD Q T
  have h2 := partsMass Q T
  have h3 : Q ∩ T = T := by
    ext p
    exact ⟨fun h => (mem_inter.mp h).2,fun h => mem_inter.mpr ⟨ht h,h⟩⟩
  rw [h3] at h1 h2
  have h4 : (N Q : ℚ) = D (Q \ T) * (N T : ℚ) + D T * (N (Q \ T) : ℚ) := by
    rw [← ratio hq,← ratio (hq.sub ht),← ratio (hq.sub (sdiff_subset : Q \ T ⊆ Q)),
        ← h1, ← h2, Nat.cast_mul]
    ring
  exact_mod_cast h4

theorem recover_block {Q : Bag} {R C : ℕ} (hq : Primes Q)
    (hRC : Nat.Coprime R C) (he : D Q = R*C) :
    ∃ T : Bag, T ⊆ Q ∧ D T = R ∧ D (Q \ T) = C := by
  let T := Q.filter (fun p => p ∣ R)
  have ht : T ⊆ Q := filter_subset _ _
  have hd : D (Q \ T)*D T = R*C := by
    have h3 : Q ∩ T = T := by
      ext p
      exact ⟨fun h => (mem_inter.mp h).2,fun h => mem_inter.mpr ⟨ht h,h⟩⟩
    rw [← he,← partsD Q T,h3]
  have htC : Nat.Coprime (D T) C := by
    apply Nat.coprime_prod_left_iff.mpr
    exact fun p hp => hRC.coprime_dvd_left (mem_filter.mp hp).2
  have hR : Nat.Coprime R (D (Q \ T)) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hp
    apply Nat.Coprime.symm
    exact (hq p hm).coprime_iff_not_dvd.mpr fun h => hn (mem_filter.mpr ⟨hm,h⟩)
  have hd1 : D T ∣ R := htC.dvd_of_dvd_mul_right (by rw [← hd]; exact dvd_mul_left _ _)
  have hd2 : R ∣ D T := hR.dvd_of_dvd_mul_left (by rw [hd]; exact dvd_mul_right _ _)
  have htR := Nat.dvd_antisymm hd1 hd2
  refine ⟨T,ht,htR,?_⟩
  rw [← htR, mul_comm (D T) C] at hd
  exact Nat.eq_of_mul_eq_mul_right (posD (hq.sub ht)) hd

/-- If the complementary product is C, the derivative of the R block
    must be congruent to n. A small reciprocal mass cannot meet the residue. -/
theorem forced_divisor {Q : Bag} {R C B n k : ℕ} (hq : Primes Q)
    (hRC : Nat.Coprime R C) (he : D Q = R*C)
    (hc : N Q ≡ C*n [MOD R]) (hn : n < R) (hb : 0 < B)
    (hsize : R < B^(k+1)) (hmiss : k*R < n*B) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ R ∧ p ≤ B := by
  obtain ⟨T,ht,hr,hd⟩ := recover_block hq hRC he
  have hx := partitionN hq ht
  rw [hr,hd] at hx
  have he1 : C * N T ≡ C*n [MOD R] := by
    rw [hx] at hc
    simpa only [Nat.ModEq,Nat.add_mod,Nat.mul_mod_right,add_zero,Nat.mod_mod] using hc
  have he2 := Nat.ModEq.cancel_left_of_coprime hRC he1
  have he3 : n ≤ N T := by
    change N T % R = n % R at he2
    rw [Nat.mod_eq_of_lt hn] at he2
    exact he2.symm.trans_le (Nat.mod_le _ _)
  by_contra he4
  have hl : ∀ p ∈ T, B ≤ p := by
    intro p hp
    exact le_of_not_gt (fun h => he4 ⟨p,hq p (ht hp),hr ▸ dvdD hp,h.le⟩)
  have hpow : B^T.card ≤ R := by rw [← hr]; exact T.pow_card_le_prod (fun p => p) B hl
  have ht' : T.card ≤ k := by
    by_contra! h
    exact (not_le_of_gt hsize) ((Nat.pow_le_pow_right hb (show k+1 ≤ T.card by omega)).trans hpow)
  have hle := tail hb hl
  rw [mul_one_div, le_div_iff₀ (by exact_mod_cast hb : (0 : ℚ) < B)] at hle
  have hle' : N T * B ≤ k*R := by
    have ht'' : (T.card : ℚ) ≤ k := by exact_mod_cast ht'
    have hh := mul_le_mul_of_nonneg_left (hle.trans ht'') (posD' (hq.sub ht)).le
    rw [← mul_assoc,ratio (hq.sub ht),hr,mul_comm (R : ℚ)] at hh
    exact_mod_cast hh
  exact (not_le_of_gt hmiss) ((Nat.mul_le_mul_right B he3).trans hle')

theorem no_small_from_factorial {B R : ℕ} (h : Nat.Coprime R (Nat.factorial B)) :
    ¬∃ p : ℕ, Nat.Prime p ∧ p ∣ R ∧ p ≤ B := by
  rintro ⟨p,hp,hr,hb⟩
  exact hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hr (Nat.dvd_factorial hp.pos hb))

end E307
