import High13
import Far13

/-! Exact logical boundary. No external enumeration is asserted here. -/
namespace E307.Level13
open Finset
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

theorem reduce (P Q : Bag) (hp : Primes P) (hq : Primes Q)
    (cp : P.card = 13) (cq : Q.card = 48) (e : mass P * mass Q = 1) :
    (∃ G R, HighWitness G R) ∨ (∃ F, Approx60 F) ∨ (∃ G R, FarWitness G R) := by
  have hn : P.Nonempty := card_pos.mp (by omega)
  let z := P.max' hn
  have hz : WithMax P Q z := ⟨⟨hp,hq,cp,cq,e⟩, max'_mem _ _, fun p h => le_max' _ p h⟩
  by_cases hu : ∀ p ∈ P.erase z, p < 797
  · have h : Low P Q z := ⟨hz,hu⟩
    by_cases hv : ∀ p ∈ Q, p ≤ 1000000
    · exact Or.inr (Or.inl ⟨_,h.approx hv⟩)
    · push Not at hv
      obtain ⟨t,ht,ht'⟩ := hv
      exact Or.inr (Or.inr ⟨_,_,h.far ht ht'⟩)
  · push Not at hu
    obtain ⟨x,hx,hx'⟩ := hu
    exact Or.inl ⟨_,_,high hz hx hx'⟩

theorem not13_48_of_checks
    (c₁ : ∀ G Q, ¬HighWitness G Q)
    (c₂ : ∀ F, ¬Approx60 F)
    (c₃ : ∀ G R, ¬FarWitness G R)
    (P Q : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (cp : P.card = 13) (cq : Q.card = 48) :
    (∑ p ∈ P, 1/(p:ℚ)) * (∑ q ∈ Q, 1/(q:ℚ)) ≠ 1 := by
  intro e
  rcases reduce P Q hp hq cp cq e with ⟨G,R,h⟩ | ⟨F,h⟩ | ⟨G,R,h⟩
  · exact c₁ G R h
  · exact c₂ F h
  · exact c₃ G R h

#print axioms reduce
#print axioms not13_48_of_checks

end E307.Level13

