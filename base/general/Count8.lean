import PrimeMass
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

open Finset
open scoped NumberTheorySymbols
namespace E307.Splice

abbrev R := ZMod 8

/-! A mod-eight count for squarefree odd products, from quadratic reciprocity. -/

def mark (z : ℤ) : R := 2 * (1 - (z : R))
def signMark (a b : ℕ) : R := mark J(a | b)

theorem mark_mul {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    mark (x * y) = mark x + mark y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

theorem mark_double {x : ℤ} (hx : x = 1 ∨ x = -1) :
    mark x + mark x = 0 := by
  rcases hx with rfl | rfl <;> decide

theorem Junit {a b : ℕ} (h : a.Coprime b) :
    J(a | b) = 1 ∨ J(a | b) = -1 := by
  apply jacobiSym.eq_one_or_neg_one
  rw [Int.gcd_natCast_natCast]; exact h

theorem mark_mul_left {a b c : ℕ} (hac : a.Coprime c) (hbc : b.Coprime c) :
    signMark (a * b) c = signMark a c + signMark b c := by
  unfold signMark
  rw [Nat.cast_mul, jacobiSym.mul_left, mark_mul (Junit hac) (Junit hbc)]

theorem qr {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) (hab : a.Coprime b) :
    signMark a b + signMark b a = ((a : R) - 1) * ((b : R) - 1) := by
  have hqr := jacobiSym.quadratic_reciprocity_if ha hb
  have hleft : signMark a b + signMark b a =
      if a % 4 = 3 ∧ b % 4 = 3 then 4 else 0 := by
    unfold signMark
    rw [← hqr]
    split
    · rcases Junit hab.symm with h | h <;> rw [h] <;> decide
    · exact mark_double (Junit hab.symm)
  rw [hleft]
  have h₁ : (a : R) = 4 * ((a / 4 : ℕ) : R) + ((a % 4 : ℕ) : R) := by
    have h := congrArg (fun z : ℕ => (z : R)) (Nat.div_add_mod a 4).symm
    push_cast at h; exact h
  have h₂ : (b : R) = 4 * ((b / 4 : ℕ) : R) + ((b % 4 : ℕ) : R) := by
    have h := congrArg (fun z : ℕ => (z : R)) (Nat.div_add_mod b 4).symm
    push_cast at h; exact h
  rw [h₁, h₂]
  rcases Nat.odd_mod_four_iff.mp ha with ha' | ha' <;>
    rcases Nat.odd_mod_four_iff.mp hb with hb' | hb' <;>
    simp only [ha', hb', Nat.cast_one, Nat.cast_ofNat] <;> grind

theorem odd_sq {a : ℕ} (ha : a % 2 = 1) : (a : R)^2 = 1 := by
  rw [← ZMod.natCast_mod a 8]
  have h : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
  rcases h with h | h | h | h <;> rw [h] <;> decide

variable {A B : Bag} {p : ℕ}

theorem d_insert (hp : p ∉ A) : D (insert p A) = p * D A := prod_insert hp

theorem n_insert (ha : Primes A) (hp : p.Prime) (hn : p ∉ A) :
    N (insert p A) = D A + p * N A := by
  have hs : Primes (insert p A) := by
    intro r hr
    rcases mem_insert.mp hr with rfl | hr
    · exact hp
    · exact ha _ hr
  have e : (N (insert p A) : ℚ) = D A + (p : ℚ) * N A := by
    rw [← ratio hs, ← ratio ha, d_insert hn, Nat.cast_mul]
    unfold mass
    rw [sum_insert hn]
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp
  exact_mod_cast e

theorem jac_step {p a d : ℕ} (hp : p % 2 = 1) (ha : a % 2 = 1)
    (hpa : p.Coprime a) (hda : d.Coprime a) :
    signMark (a + p * d) (p * a) =
       signMark d a + ((p : R) - 1) * ((a : R) - 1) := by
  have h₁ : J(↑(a + p * d : ℕ) | p) = J(a | p) := by
    apply jacobiSym.mod_left'; push_cast; simp
  have h₂ : J(↑(a + p * d : ℕ) | a) = J(↑(p * d : ℕ) | a) := by
    apply jacobiSym.mod_left'; push_cast; simp
  unfold signMark
  rw [jacobiSym.mul_right' _ (show p ≠ 0 by omega) (show a ≠ 0 by omega),
     h₁, h₂, mark_mul (Junit hpa.symm) (Junit (hpa.mul_left hda))]
  change signMark a p + signMark (p * d) a = _
  rw [mark_mul_left hpa hda, ← qr hp ha hpa]
  unfold signMark; ring

/-- For an odd squarefree product n with derivative d, the factor count
    modulo eight is 1 + n (d - 1) + 2 (1 - Jacobi(d,n)). -/
theorem count8 (hA : Primes A) (ho : D A % 2 = 1) :
    (A.card : R) = 1 + (D A : R) * ((N A : R) - 1) + signMark (N A) (D A) := by
  induction A using Finset.induction_on with
  | empty =>
    simp [D, N, signMark, jacobiSym.one_right, mark]
  | @insert p A hn ih =>
    have h : Primes A := hA.sub (subset_insert p A)
    have hp := hA p (mem_insert_self p A)
    have hpa : p.Coprime (D A) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro r hr
      exact (Nat.coprime_primes hp (h r hr)).mpr (fun he => hn (he ▸ hr))
    rw [d_insert hn, Nat.mul_mod] at ho
    have h₁ : p % 2 = 1 := by
      by_contra! hh
      rw [show p % 2 = 0 by omega, zero_mul] at ho
      contradiction
    have h₂ : D A % 2 = 1 := by rwa [h₁, one_mul, Nat.mod_mod] at ho
    rw [card_insert_of_notMem hn, d_insert hn, n_insert h hp hn,
        jac_step h₁ h₂ hpa (reduced h).symm]
    push_cast
    rw [ih h h₂]
    have hp2 := odd_sq h₁
    have ha2 := odd_sq h₂
    linear_combination - (D A : R) * (N A : R) * hp2 - (p : R) * ha2

#print axioms count8
end E307.Splice

