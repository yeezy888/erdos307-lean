import Sieve
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Log
import Mathlib.Data.Int.ModEq
open Finset
namespace E307.PS


variable {A B : Bag} {Y R J : ℕ} {s : Finset Bag}

/-- Our sample is arbitrary. Every label corresponds to a squarefree positive integer. -/
def Sample (s : Finset Bag) (Y : ℕ) := ∀ A ∈ s, Primes A ∧ D A ≤ Y

theorem d_inj (ha : Primes A) (hb : Primes B) (e : D A = D B) : A = B := by
  have h₁ : (D A).primeFactors = A := Nat.primeFactors_prod ha
  have h₂ : (D B).primeFactors = B := Nat.primeFactors_prod hb
  rw [← h₁,e,h₂]

theorem det_ne (ha : Primes A) (hb : Primes B) (hne : A ≠ B) : det A B ≠ 0 := by
  intro h
  have e : N A*D B = N B*D A := by
    rw [det,sub_eq_zero] at h
    exact_mod_cast h
  apply hne
  apply d_inj ha hb
  apply Nat.dvd_antisymm
  · apply (reduced ha).dvd_of_dvd_mul_left
    rw [e]; exact dvd_mul_left _ _
  · apply (reduced hb).dvd_of_dvd_mul_left
    rw [← e]; exact dvd_mul_left _ _

theorem card_small (hs : Sample s Y) : s.card ≤ Y := by
  rw [← card_range Y]
  apply card_le_card_of_injOn (fun A => D A - 1)
  · intro A h
    obtain ⟨ha,he⟩ := hs A h
    have hp := posD ha
    exact mem_range.mpr (show D A - 1 < Y by omega)
  · intro A ha B hb e
    have hA := (hs A ha).1
    have hB := (hs B hb).1
    change D A - 1 = D B - 1 at e
    exact d_inj hA hB (by have := posD hA; have := posD hB; omega)

theorem two_pow_le (ha : Primes A) : 2^A.card ≤ D A := by
  rw [← prod_const (s := A) 2]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p h => (ha p h).two_le)

theorem card_pow (ha : Primes A) (h : D A ≤ 2^J) : A.card ≤ J := by
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp ((two_pow_le ha).trans h)

theorem n_small (ha : Primes A) (he : D A ≤ Y) : N A ≤ A.card*Y := by
  calc
    _ ≤ ∑ _ ∈ A, Y := by
      apply sum_le_sum
      intro p hp
      exact le_trans (Nat.le_of_dvd (posD ha) ⟨p,(splitD hp).symm⟩) he
    _ = _ := by simp

theorem det_le (ha : Primes A) (hb : Primes B) (hA : D A ≤ Y) (hB : D B ≤ Y)
    (hca : A.card ≤ J) (hcb : B.card ≤ J) :
    (det A B).natAbs ≤ J*Y^2 := by
  have h (C E : Bag) (hc : Primes C) (hi : D C ≤ Y) (hj : D E ≤ Y) (hk : C.card ≤ J) :
      N C*D E ≤ J*Y^2 := by
    rw [sq,← mul_assoc]
    exact Nat.mul_le_mul ((n_small hc hi).trans (Nat.mul_le_mul_right Y hk)) hj
  have hab := h A B ha hA hB hca
  have hba := h B A hb hB hA hcb
  rw [det,← Nat.cast_mul,← Nat.cast_mul]
  omega

theorem obs_bound (ha : Primes A) (hb : Primes B) (hA : D A ≤ Y) (hB : D B ≤ Y)
    (hy : Y ≤ 2^J) : (obstruction A B).natAbs ≤ 2^(5*J) := by
  have hc (T : Bag) (ht : Primes T) (hT : D T ≤ Y) : T.card ≤ Y :=
    Nat.lt_two_pow_self.le.trans ((two_pow_le ht).trans hT)
  rw [obstruction,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
  calc
    _ ≤ Y*Y*(Y*Y^2) := Nat.mul_le_mul (Nat.mul_le_mul hA hB)
      (det_le ha hb hA hB (hc A ha hA) (hc B hb hB))
    _ = Y^5 := by ring
    _ ≤ (2^J)^5 := Nat.pow_le_pow_left hy 5
    _ = 2^(5*J) := by rw [← pow_mul,Nat.mul_comm J]

theorem few_primes (hs : Sample s Y) (hy : Y ≤ 2^J) (P : Finset Aux) : Few s P (5*J) := by
  intro A ha B hb hne
  obtain ⟨ha',hA⟩ := hs A ha
  obtain ⟨hb',hB⟩ := hs B hb
  let n := (obstruction A B).natAbs
  have hp : 0 < n := by
    unfold n
    rw [Int.natAbs_pos,obstruction]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast (posD ha').ne')
      (by exact_mod_cast (posD hb').ne')) (det_ne ha' hb' hne)
  have hk : (bad P A B).card ≤ n.primeFactors.card := by
    apply card_le_card_of_injOn Subtype.val
    · intro p h
      exact Nat.mem_primeFactors.mpr ⟨p.property.1, Int.natCast_dvd.mp (mem_filter.mp h).2, hp.ne'⟩
    · exact fun _ _ _ _ h => Subtype.ext h
  exact hk.trans (card_pow (fun _ h => (Nat.mem_primeFactors.mp h).1)
    ((Nat.le_of_dvd hp (Nat.prod_primeFactors_dvd n)).trans (obs_bound ha' hb' hA hB hy)))

end E307.PS

