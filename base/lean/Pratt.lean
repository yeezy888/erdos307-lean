import Mathlib.NumberTheory.LucasPrimality
import PrimeMass

/-! Lucas / Pratt prime certificates. All computations below use only
    reduction of natural-number operations, including modular powering. -/
namespace E307.Cert

def modPow (a p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n =>
     let b := modPow a p k (n / 2)
     (b * b * (if n % 2 = 0 then 1 else a)) % p

theorem modPow_spec (a p k n : ℕ) (hn : n < 2^k) :
    (modPow a p k n : ZMod p) = (a : ZMod p)^n := by
  induction k generalizing n with
  | zero =>
      have : n = 0 := by simp at hn; omega
      subst n
      simp [modPow]
  | succ k ih =>
      rw [pow_succ] at hn
      have ht := ih (n/2) (by omega)
      rw [modPow, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ht]
      split_ifs with h
      · rw [Nat.cast_one, mul_one, ← pow_add]
        congr 1
        omega
      · rw [← pow_add, ← pow_succ]
        congr 1
        omega

def PrimeList (l : List ℕ) : Prop := ∀ x ∈ l, Nat.Prime x
theorem nil_primes : PrimeList [] := by simp [PrimeList]

theorem cons_prime {p : ℕ} {l : List ℕ} (hp : Nat.Prime p) (hl : PrimeList l) :
    PrimeList (p :: l) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | ht
  · exact hp
  · exact hl x ht

theorem divisor_mem {q : ℕ} (hq : Nat.Prime q) (l : List ℕ) (hl : PrimeList l)
    (hd : q ∣ l.prod) : q ∈ l := by
  induction l with
  | nil =>
      rw [List.prod_nil] at hd
      exact False.elim (hq.ne_one (Nat.dvd_one.mp hd))
  | cons p l ih =>
      rw [List.prod_cons, hq.dvd_mul] at hd
      apply List.mem_cons.mpr
      rcases hd with h|h
      · exact Or.inl (((Nat.dvd_prime (hl p (by simp))).mp h).resolve_left hq.ne_one)
      · exact Or.inr (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) h)

theorem certify (p a k : ℕ) (l : List ℕ)
    (hb : 1 < p ∧ p < 2^k) (hf : l.prod = p-1) (hl : PrimeList l)
    (h1 : modPow a p k (p-1) = 1)
    (h2 : l.all (fun q => modPow a p k ((p-1) / q) % p != 1) = true) : Nat.Prime p := by
  apply lucas_primality p (a : ZMod p)
  · rw [← modPow_spec a p k (p-1) (by omega), h1, Nat.cast_one]
  · intro q hq hd
    rw [← hf] at hd
    have mem := divisor_mem hq l hl hd
    have hn := List.all_eq_true.mp h2 q mem
    have hlt : (p-1) / q < 2^k :=
      (Nat.div_le_self _ _).trans_lt (by omega)
    rw [← modPow_spec a p k _ hlt]
    intro h
    have hh : modPow a p k ((p-1) / q) % p = 1 % p :=
      (ZMod.natCast_eq_natCast_iff' _ 1 p).mp (by simpa using h)
    rw [Nat.mod_eq_of_lt hb.1] at hh
    simp [hh] at hn

end E307.Cert
