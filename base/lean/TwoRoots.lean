import Tail

/-! All the roots of the first square equation modulo a product of two primes. -/
namespace E307

theorem two_roots {p a b d s : ℕ} (hp : Nat.Prime p)
    (ha : a^2 % p = d % p) (hb : b^2 % p = d % p) (hne : a%p ≠ b%p)
    (hs : s^2 % p = d % p) : s ≡ a [MOD p] ∨ s ≡ b [MOD p] := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have h1 := (ZMod.natCast_eq_natCast_iff' (s^2) (a^2) p).mpr (hs.trans ha.symm)
  have h2 := (ZMod.natCast_eq_natCast_iff' (b^2) (a^2) p).mpr (hb.trans ha.symm)
  rw [Nat.cast_pow, Nat.cast_pow, sq_eq_sq_iff_eq_or_eq_neg] at h1 h2
  have hn : (b : ZMod p) ≠ a := fun h =>
    hne ((ZMod.natCast_eq_natCast_iff' a b p).mp h.symm)
  rcases h1 with h|h
  · exact Or.inl ((ZMod.natCast_eq_natCast_iff _ _ _).mp h)
  · exact Or.inr ((ZMod.natCast_eq_natCast_iff _ _ _).mp (h.trans (h2.resolve_left hn).symm))

abbrev Grid (p q d a b c e : ℕ) : Prop :=
    p ≠ q ∧ a < p*q ∧ b < p*q ∧ c < p*q ∧ e < p*q ∧
    a^2%p = d%p ∧ c^2%p = d%p ∧ a%p ≠ c%p ∧
    a^2%q = d%q ∧ b^2%q = d%q ∧ a%q ≠ b%q ∧
    a%p = b%p ∧ a%q = c%q ∧ c%p = e%p ∧ b%q = e%q

theorem grid_roots {p q d s a b c e : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (test : Grid p q d a b c e) (hlt : s < p*q) (hs : s^2 ≡ d [MOD p*q]) :
    s = a ∨ s = b ∨ s = c ∨ s = e := by
  obtain ⟨hne,la,lb,lc,le',ap,cp,ac,aq,bq,ab,h1,h2,h3,h4⟩ := test
  have hc := (Nat.coprime_primes hp hq).mpr hne
  have hp' := hs.of_dvd (dvd_mul_right p q)
  have hq' := hs.of_dvd (dvd_mul_left q p)
  have norm : ∀ r : ℕ, r < p*q → s ≡ r [MOD p] → s ≡ r [MOD q] → s = r :=
    fun r hr hu hv => ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hu,hv⟩).eq_of_lt_of_lt hlt hr
  rcases two_roots hp ap cp ac hp' with h|h <;> rcases two_roots hq aq bq ab hq' with i|i
  · exact Or.inl (norm a la h i)
  · exact Or.inr (Or.inl (norm b lb (h.trans h1) i))
  · exact Or.inr (Or.inr (Or.inl (norm c lc h (i.trans h2))))
  · exact Or.inr (Or.inr (Or.inr (norm e le' (h.trans h3) (i.trans h4))))

theorem residue_of_tail {s z a d : ℕ} (he : s^2 = a*z+d) : s^2 ≡ d [MOD a] := by
  change s^2 % a = d%a
  rw [he, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]

end E307
