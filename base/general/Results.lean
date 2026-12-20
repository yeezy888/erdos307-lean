import Growth
import Slices

namespace E307.Splice

/-- All three alternatives from the original reciprocal-product hypothesis.
    The first clause covers shift 0, the final two shift 1. -/
theorem alternatives {q m y : ℕ} {Q : Bag} (hQ : Primes Q) (hq : Nat.Prime q)
    (ho : q % 2 = 1) (hy : Nat.Prime y) (hm : m % 2 = 1)
    (hY : y+2 = (q+2)*m^2) (hne : q ≠ y) (he : mass {2,q,y} * mass Q = 1) :
    ∃ A B : Bag, Primes A ∧ Primes B ∧ A ∪ B = Q ∧ A.card + B.card = Q.card ∧
      D A + 2 = (q+2)*m ∧ D B = (q+2)*m+2 ∧
     ((N A + q = q*m ∧ N B = q*(m+1) ∧
       ((q%4=1 ∧ A.card%8=0 ∧ B.card%8=2) ∨
        (q%4=3 ∧ A.card%8=6 ∧ B.card%8=0))) ∨
      (N A + q = q*m+D A ∧ N B + D B = q*(m+1) ∧
       ((q%4=1 ∧ A.card%8=1 ∧ B.card%8=1 ∧ 9 ≤ B.card ∧ 9^9*m^8+2*m+2 < q) ∨
        (q%4=3 ∧ A.card%8=7 ∧ B.card%8=7 ∧ 7 ≤ B.card ∧ 7^7*m^6+2*m+2 < q)))) := by
  obtain ⟨A,B,e,hA,hB,hu,hc,ha,hb,he',h₁,h₂,ca,cb⟩ :=
    split8 hQ hq ho hy hm hY hne he
  refine ⟨A,B,hA,hB,hu,hc,ha,hb,?_⟩
  have ra : A.card%8 = (eps q - 1 + (e:R)).val := by rw [← ca,ZMod.val_natCast]
  have rb : B.card%8 = (eps q + 1 - (e:R)).val := by rw [← cb,ZMod.val_natCast]
  rcases (show e=0 ∨ e=1 by omega) with rfl | rfl
  · refine Or.inl ⟨by simpa using h₁, by simpa using h₂,?_⟩
    rcases Nat.odd_mod_four_iff.mp ho with h | h
    · rw [eps,if_pos h] at ra rb
      exact Or.inl ⟨h,ra.trans (by decide),rb.trans (by decide)⟩
    · rw [eps,if_neg (by omega)] at ra rb
      exact Or.inr ⟨h,ra.trans (by decide),rb.trans (by decide)⟩
  · rw [one_mul] at h₁ h₂
    refine Or.inr ⟨h₁,h₂,?_⟩
    rcases case_two_growth hB ho hm hb h₂ with ⟨h,h'⟩ | ⟨h,h'⟩
    · rw [eps,if_pos h] at ra
      exact Or.inl ⟨h,ra.trans (by decide),h'⟩
    · rw [eps,if_neg (by omega)] at ra
      exact Or.inr ⟨h,ra.trans (by decide),h'⟩

#print axioms alternatives
#print axioms E307.Shift.sqrt_bound
#print axioms E307.Shift.uniform_slices

end E307.Splice

