import Divisor
import Pratt
import Mathlib.FieldTheory.Finite.Basic

namespace E307
open Cert

/-- A short order certificate gives a simultaneous lower bound on all
    prime factors of R. No primality assumption on R is made. -/
theorem factor_order {R t L k : ℕ} (hL : Nat.Prime L)
    (hc : Nat.Coprime t R) (hk : L < 2^k)
    (hpow : modPow (t+1) R k L = 1)
    {p : ℕ} (hp : Nat.Prime p) (hd : p ∣ R) : L < p := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  letI : Fact (Nat.Prime L) := ⟨hL⟩
  have he : (t+1)^L ≡ 1 [MOD R] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_pow,← modPow_spec (t+1) R k L hk,hpow]
  have hpw : ((↑(t+1 : ℕ) : ZMod p))^L = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff ((t+1)^L) 1 p).mpr (he.of_dvd hd)
    rwa [Nat.cast_pow,Nat.cast_one] at h
  have hne : (↑(t+1 : ℕ) : ZMod p) ≠ 1 := by
    intro h
    rw [Nat.cast_add,Nat.cast_one,add_eq_right] at h
    have hd' := (ZMod.natCast_eq_zero_iff t p).mp h
    exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hd' hd)
  have hn : (↑(t+1 : ℕ) : ZMod p) ≠ 0 := by
    intro h
    rw [h,zero_pow hL.ne_zero] at hpw
    exact zero_ne_one hpw
  have ho : orderOf (↑(t+1 : ℕ) : ZMod p) = L := orderOf_eq_prime_iff.mpr ⟨hpw,hne⟩
  have hs := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (p := p) hn)
  rw [ho] at hs
  have h := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hs
  exact lt_of_le_of_lt h (Nat.sub_lt hp.pos (by decide))

theorem order_obstruction {Q : Bag} {R C n L k t j : ℕ}
    (hq : Primes Q) (hRC : Nat.Coprime R C) (he : D Q = R*C)
    (hc : N Q ≡ C*n [MOD R]) (hn : n < R)
    (hsize : R < L^(j+1)) (hmiss : j*R < n*L)
    (hL : Nat.Prime L) (ht : Nat.Coprime t R)
    (hk : L < 2^k) (hpow : modPow (t+1) R k L = 1) : False := by
  obtain ⟨p,hp,hd,hb⟩ := forced_divisor hq hRC he hc hn hL.pos hsize hmiss
  exact (not_lt_of_ge hb) (factor_order hL ht hk hpow hp hd)

end E307
