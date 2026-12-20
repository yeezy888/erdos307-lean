import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Elementary denominator facts for the prime-set form of Erdős 307. -/

namespace E307
open Finset

abbrev Bag := Finset ℕ
def Primes (A : Bag) := ∀ a ∈ A, Nat.Prime a
def mass (A : Bag) : ℚ := ∑ a ∈ A, 1 / (a : ℚ)
def D (A : Bag) := ∏ a ∈ A, a
def N (A : Bag) := ∑ a ∈ A, D (A.erase a)

variable {A B : Bag}

theorem posD (h : Primes A) : 0 < D A :=
  Finset.prod_pos fun i hi => (h i hi).pos

theorem posD' (h : Primes A) : (0 : ℚ) < D A := by exact_mod_cast posD h

theorem dvdD {p : ℕ} (hp : p ∈ A) : p ∣ D A :=
  Finset.dvd_prod_of_mem (fun x => x) hp

theorem splitD {p : ℕ} (hp : p ∈ A) : D (A.erase p) * p = D A :=
  A.prod_erase_mul (fun x => x) hp

theorem splitMass {p : ℕ} (hp : p ∈ A) :
    mass (A.erase p) + 1 / (p : ℚ) = mass A :=
  A.sum_erase_add (fun x => 1 / (x : ℚ)) hp

theorem mass_nonneg (A : Bag) : 0 ≤ mass A :=
  Finset.sum_nonneg fun i _ => by positivity

theorem ratio (h : Primes A) : (D A : ℚ) * mass A = N A := by
  unfold mass N
  rw [Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have h0 : (0 : ℚ) < a := by exact_mod_cast (h a ha).pos
  rw [mul_one_div, div_eq_iff h0.ne']
  exact_mod_cast (splitD ha).symm

theorem reduced (h : Primes A) : (D A).Coprime (N A) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  apply (h p hp).coprime_iff_not_dvd.mpr
  have he : p.Coprime (D (A.erase p)) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    obtain ⟨hne, hm⟩ := mem_erase.mp hr
    exact (Nat.coprime_primes (h p hp) (h r hm)).mpr hne.symm
  have hm : p ∣ ∑ r ∈ A.erase p, D (A.erase r) := by
    apply Finset.dvd_sum
    intro r hr
    exact dvdD (mem_erase.mpr ⟨(mem_erase.mp hr).1.symm, hp⟩)
  unfold N
  rw [← A.sum_erase_add (fun r => D (A.erase r)) hp, Nat.dvd_add_right hm]
  exact (h p hp).coprime_iff_not_dvd.mp he

theorem exchange (ha : Primes A) (hb : Primes B) (e : mass A * mass B = 1) :
    D B = N A := by
  have eq : N A * N B = D A * D B := by
    have q : (N A : ℚ) * N B = (D A : ℚ) * D B := by
      rw [← ratio ha, ← ratio hb]
      calc
        _ = (D A : ℚ) * D B * (mass A * mass B) := by ring
        _ = _ := by rw [e, mul_one]
    exact_mod_cast q
  apply Nat.dvd_antisymm
  · exact (reduced hb).dvd_of_dvd_mul_right (eq.symm ▸ dvd_mul_left (D B) (D A) :
        D B ∣ N A * N B)
  · apply (reduced ha).symm.dvd_of_dvd_mul_left
    exact eq ▸ dvd_mul_right (N A) (N B)

theorem separated (ha : Primes A) (hb : Primes B) (e : mass A * mass B = 1) :
    Disjoint A B := by
  apply disjoint_left.mpr
  intro p hpa hpb
  have hp := dvdD hpb
  rw [exchange ha hb e] at hp
  exact (ha p hpa).coprime_iff_not_dvd.mp (Nat.coprime_prod_left_iff.mp (reduced ha) p hpa) hp

theorem parity (hodd : D A % 2 = 1) : N A % 2 = A.card % 2 := by
  have he : ∀ r ∈ A, D (A.erase r) % 2 = 1 := by
    intro r hr
    rw [← splitD hr, Nat.mul_mod] at hodd
    by_contra! hf
    have h0 : D (A.erase r) % 2 = 0 := by omega
    simp [h0] at hodd
  unfold N
  rw [Finset.sum_nat_mod, Finset.sum_congr (s₂ := A) (g := fun _ => 1) rfl he]
  simp

theorem partsD (A B : Bag) : D (A \ B) * D (A ∩ B) = D A := by
  have hh : A \ B = A \ (A ∩ B) := by ext i; simp
  rw [hh]
  exact Finset.prod_sdiff (inter_subset_left)

theorem partsMass (A B : Bag) : mass (A \ B) + mass (A ∩ B) = mass A := by
  have hh : A \ B = A \ (A ∩ B) := by ext i; simp
  rw [hh]
  exact Finset.sum_sdiff (inter_subset_left)

theorem Primes.sub (h : Primes A) (hb : B ⊆ A) : Primes B :=
  fun p hp => h p (hb hp)

end E307
