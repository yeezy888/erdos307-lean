import Primes

open Finset
namespace E307.PS


variable {s : Finset Bag} {P : Finset Aux} {F : Finset (Bag × Bag)}
  {R J Y K : ℕ} {m : ℤ}

theorem uncond_sieve (hf : Few s P K) (hp : ∀ p ∈ P, p.val ≤ R) (hr : 0 < R)
    (hs : F ⊆ s ×ˢ s)
    (he : ∀ z ∈ F, z.1 ≠ z.2 ∧ ∃ d : ℕ, det z.1 z.2 = m*d^2) :
    F.card * P.card^2 ≤ 4*R*(s.card*P.card^2+s.card^2*K^2) := by
  by_cases hk : 2*K ≤ P.card
  · exact square_sieve hf hp hk hs he
  have hh := card_le_card hs
  rw [card_product,← sq] at hh
  calc
    _ ≤ s.card^2 * (2*K)^2 := Nat.mul_le_mul hh (Nat.pow_le_pow_left (by omega) _)
    _ = 4*1*(s.card^2*K^2) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) (Nat.le_add_left _ _)

theorem parameter_bound {n L M : ℕ} (hl : 0 < L) (hj : 0 < J)
    (hu : Y ≤ (4*J*L)^2) (hm : M ≤ Y)
    (h : n * L^2 ≤ 4*R*(M*L^2+M^2*(5*J)^2)) :
    n ≤ 1604*J^4*R*Y := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hl : 0 < L^2)
  have h₁ : 1 ≤ J^4 := Nat.pow_pos hj
  calc
    _ ≤ _ := h
    _ ≤ 4*R*(Y*L^2*J^4+(Y*(4*J*L)^2)*(5*J)^2) := by
      apply Nat.mul_le_mul_left
      apply Nat.add_le_add
      · exact (Nat.mul_le_mul_right _ hm).trans (Nat.le_mul_of_pos_right _ h₁)
      · rw [sq M]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hm (hm.trans hu))
    _ = _ := by ring

/-- Explicit 3/2 exponent. The pair set F need not be the whole fiber.
    The inequality holds also for negative signed quotients. -/
theorem fixed_quotient (hs : Sample s Y) (hy : Y ≤ 2^J)
    (hr : 3 ≤ R) (hr' : R ≤ 2^J) (hu : Y ≤ R^2)
    (hF : F ⊆ s ×ˢ s)
    (he : ∀ z ∈ F, z.1 ≠ z.2 ∧ ∃ d : ℕ, det z.1 z.2 = m*d^2) :
    F.card ≤ 1604*J^4*R*Y := by
  obtain ⟨P,hp,hl,hR⟩ := test_primes hr hr'
  have hj : 0 < J := by
    by_contra! h; rw [show J=0 by omega,pow_zero] at hr'; omega
  exact parameter_bound hl hj (hu.trans (Nat.pow_le_pow_left hR _)) (card_small hs)
    (uncond_sieve (few_primes hs hy P) hp (by omega) hF he)

#print axioms fixed_quotient
end E307.PS

