import Count8

open Finset
open scoped NumberTheorySymbols
namespace E307.Splice
variable {A B : Bag} {q m d a b h : ℕ}


theorem four_eq (ha : a % 2 = 1) : 4 * (a : R) = 4 := by
  obtain ⟨s, hs⟩ := Nat.odd_iff.mpr ha
  rw [hs]; push_cast; grind

theorem signTwo (ho : a % 2 = 1) : J(2 | a) = 1 ∨ J(2 | a) = -1 := by
  rw [jacobiSym.at_two (Nat.odd_iff.mpr ho), ZMod.χ₈_nat_eq_if_mod_eight]
  split
  · omega
  · split <;> simp

theorem mark_neg1 (ho : a % 2 = 1) : mark J(-1 | a) = 2 * ((a : R) - 1) := by
  rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr ho), ← ZMod.natCast_mod a 8]
  rcases Nat.odd_mod_four_iff.mp ho with h4 | h4
  · rw [ZMod.χ₄_nat_one_mod_four h4]
    have hh : a % 8 = 1 ∨ a % 8 = 5 := by omega
    rcases hh with hh | hh <;> rw [hh] <;> decide
  · rw [ZMod.χ₄_nat_three_mod_four h4]
    have hh : a % 8 = 3 ∨ a % 8 = 7 := by omega
    rcases hh with hh | hh <;> rw [hh] <;> decide

theorem Jminus (ho : a % 2 = 1) : J(-1 | a) = 1 ∨ J(-1 | a) = -1 := by
  rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr ho)]
  rcases Nat.odd_mod_four_iff.mp ho with h4 | h4
  · exact Or.inl (ZMod.χ₄_nat_one_mod_four h4)
  · exact Or.inr (ZMod.χ₄_nat_three_mod_four h4)

theorem mark_neg2 (ho : a % 2 = 1) :
    mark J(-2 | a) = 2 * ((a : R) - 1) + mark J(2 | a) := by
  rw [show (-2:ℤ) = (-1) * 2 by decide, jacobiSym.mul_left,
    mark_mul (Jminus ho) (signTwo ho), mark_neg1 ho]

/-- Character of q modulo four, valued in the ring modulo eight. -/
def eps (q : ℕ) : R := if q % 4 = 1 then 1 else -1

theorem two_shift (hq : q % 2 = 1) :
    1 + 3 * (q : R) + mark J(2 | q + 2) = eps q - 1 := by
  have hh : (q + 2) % 2 = 1 := by omega
  rw [jacobiSym.at_two (Nat.odd_iff.mpr hh), ZMod.χ₈_nat_eq_if_mod_eight, ← ZMod.natCast_mod q 8]
  unfold eps
  have hq4 : q % 4 = q % 8 % 4 := by omega
  have hh8 : (q + 2) % 8 = (q % 8 + 2) % 8 := by omega
  rw [hh, hq4, hh8]
  have h : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by omega
  rcases h with h | h | h | h <;> rw [h] <;> decide

theorem qr_flip (ha : a % 2 = 1) (hb : b % 2 = 1) (hc : a.Coprime b) :
    signMark a b = ((a : R) - 1) * ((b : R) - 1) + signMark b a := by
  have hh : signMark b a + signMark b a = 0 := mark_double (Junit hc.symm)
  rw [← qr ha hb hc, add_assoc, hh, add_zero]

theorem mark_switch (hh : h % 2 = 1) (ha : a % 2 = 1) (hc : h.Coprime a)
    (hd : d.Coprime a) (hq : q.Coprime a) (s : ℤ)
    (he : (h : ℤ) * d ≡ s * (q : ℤ)^2 [ZMOD (a : ℤ)]) :
    signMark d a = mark J(s | a) + ((h : R) - 1) * ((a : R) - 1) + signMark a h := by
  have hc' : Int.gcd (q : ℤ) (a : ℤ) = 1 := by rw [Int.gcd_natCast_natCast]; exact hq
  have hx : signMark (h*d) a = mark J(s | a) := by
    unfold signMark
    rw [Nat.cast_mul, jacobiSym.mod_left' he, jacobiSym.mul_left,
         jacobiSym.sq_one' hc', mul_one]
  rw [mark_mul_left hc hd] at hx
  have h0 : signMark h a + signMark h a = 0 := mark_double (Junit hc)
  rw [add_assoc, ← qr_flip hh ha hc, ← hx, add_right_comm, h0, zero_add]

theorem offTwo (hh : h % 2 = 1)
    (he : a + 2 = h * m ∨ a = h * m + 2) : h.Coprime a := by
  have he' : Nat.gcd h a ∣ 2 := by
    have hd : Nat.gcd h a ∣ h*m := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    have he₁ := Nat.gcd_dvd_right h a
    rcases he with he | he
    · rw [← he] at hd
      exact (Nat.dvd_add_right he₁).mp hd
    · exact (Nat.dvd_add_right hd).mp (he ▸ he₁ : Nat.gcd h a ∣ h * m + 2)
  have hn : ¬ 2 ∣ Nat.gcd h a := fun c => by
    have := Nat.dvd_trans c (Nat.gcd_dvd_left h a)
    omega
  exact (Nat.dvd_prime Nat.prime_two).mp he' |>.resolve_right (fun e => hn (by rw [e]))

theorem cast_eq {x y : ℕ} (h : x = y) : (x : R) = (y : R) :=
  congrArg (fun z : ℕ => (z : R)) h

#print axioms mark_switch
end E307.Splice

