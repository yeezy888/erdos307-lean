import Mathlib.FieldTheory.Finite.Basic
import PrattNodes
import TwoRoots

namespace E307
open Finset Cert
set_option maxHeartbeats 5000000
set_option maxRecDepth 64000

/-- A divisor on which the constant term is a nonsquare suffices, uniformly in z. -/
theorem nonresidue {p s d : ℕ} (hp : Nat.Prime p) (hs : s^2 ≡ d [MOD p])
    (k : ℕ) (test : 2*((p-1)/2) = p-1 ∧ (p-1)/2 < 2^k ∧ ¬ p ∣ d ∧
      modPow d p k ((p-1)/2) % p ≠ 1) : False := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨he,hk,hn,hm⟩ := test
  have hh := (ZMod.natCast_eq_natCast_iff (s^2) d p).mpr hs
  rw [Nat.cast_pow] at hh
  have hz : (s : ZMod p) ≠ 0 := by
    intro h
    apply hn
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [← hh,h]
    simp
  have hw : (modPow d p k ((p-1)/2) : ZMod p) = (↑(1 : ℕ) : ZMod p) := by
    rw [modPow_spec d p _ _ hk, ← hh, ← pow_mul, he, Nat.cast_one]
    exact ZMod.pow_card_sub_one_eq_one (p := p) hz
  have hd := (ZMod.natCast_eq_natCast_iff' _ 1 p).mp hw
  rw [Nat.mod_eq_of_lt hp.one_lt] at hd
  exact hm hd

/-- No choice of the fresh prime can complete this 60-prime core. -/
theorem exclude_1087 (P Q : Finset ℕ) (z : ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (hfresh : z ∉ fixedCore 1087) (hu : P ∪ Q = insert z (fixedCore 1087))
    (he : (∑ p ∈ P, 1 / (p : ℚ)) * (∑ q ∈ Q, 1 / (q : ℚ)) = 1) :
    False := by
  obtain ⟨hc,_,_,hs⟩ := tail_equations hp hq he hfresh hu
  obtain ⟨hd,hn⟩ := fixedValues
    (d := 97411432114200798027775852652810167581780733707368319611504403503338431008496975306568818209333480347907690366284470)
    (n := 195133954967371506480180446235221472334875206249919591250834529248440538933991856687102125628441197084567313385438889)
    hc (by decide +kernel) (by decide +kernel)
  rw [hd,hn] at hs
  exact nonresidue pr385696638034150544760458636615201
    ((residue_of_tail hs).of_dvd (by decide +kernel)) 110 (by decide +kernel)
end E307
#print axioms E307.exclude_1087
