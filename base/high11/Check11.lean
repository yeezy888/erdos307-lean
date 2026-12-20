import Reduce11
import Witness11

namespace E307.Level11

theorem conditional
    (hi : ∀ G Q, ¬ HighWitness G Q)
    (mid : ∀ F : Bag, Primes F → F.card = 60 → (∀ p ∈ F, p ≤ 300000) → 2 < mass F →
       ∃ (V Y : ℕ) (c d r : ℤ), Bracket F V Y ∧ Row ((V:ℤ)+Y-2^247) c d r)
    (far : ∀ G R, ¬ FarWitness G R)
    (P Q : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (cp : P.card = 11) (cq : Q.card = 50) :
    (∑ p ∈ P, 1/(p:ℚ)) * (∑ q ∈ Q, 1/(q:ℚ)) ≠ 1 := by
  refine not11_50_of_checks hi ?_ far P Q hp hq cp cq
  intro F he
  obtain ⟨V,Y,c,d,r,hv,hr⟩ := mid F he.1 he.2.1 he.2.2.1 he.2.2.2.1
  exact no_approx hv hr he

#print axioms conditional

end E307.Level11
