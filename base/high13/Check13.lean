import Reduce13
import Witness13

namespace E307.Level13

theorem conditional
    (hi : ∀ G Q, ¬ HighWitness G Q)
    (mid : ∀ F : Bag, Primes F → F.card = 60 → (∀ p ∈ F, p ≤ 1000000) → 2 < mass F →
       ∃ (V Y : ℕ) (c d r W : ℤ), Bracket F V Y ∧ Row ((V:ℤ)+Y-2^247) c d r W ∧ 2^278 ≤ (Y:ℤ)*W)
    (far : ∀ G R, ¬ FarWitness G R)
    (P Q : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (cp : P.card = 13) (cq : Q.card = 48) :
    (∑ p ∈ P, 1/(p:ℚ)) * (∑ q ∈ Q, 1/(q:ℚ)) ≠ 1 := by
  refine not13_48_of_checks hi ?_ far P Q hp hq cp cq
  intro F he
  obtain ⟨V,Y,c,d,r,W,hv,hr,hy⟩ := mid F he.1 he.2.1 he.2.2.1 he.2.2.2.1
  exact no_approx hv hr hy he

#print axioms conditional

end E307.Level13

