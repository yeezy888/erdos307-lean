import Symbols

open Finset
namespace E307.PS

/-! Second moment of the quadratic tests.
    The two-coordinate argument even accepts equal auxiliary primes. -/
variable {P : Finset Aux} {s : Finset Bag} {m : ℤ} {K R : ℕ} {A B : Bag}

def bad (P : Finset Aux) (A B : Bag) : Finset Aux :=
  P.filter fun p => (p.val:ℤ) ∣ obstruction A B

def Few (s : Finset Bag) (P : Finset Aux) (K : ℕ) :=
  ∀ A ∈ s, ∀ B ∈ s, A ≠ B → (bad P A B).card ≤ K

def test (P : Finset Aux) (m : ℤ) (z : Bag × Bag) : ℤ :=
  ∑ p ∈ P, symbol p m z.1 z.2

theorem detected (h : (bad P A B).card ≤ K) (hk : 2*K ≤ P.card)
    {d : ℕ} (e : det A B = m*d^2) :
    (P.card:ℤ)^2 ≤ 4*(test P m (A,B))^2 := by
  have eq : test P m (A,B) + (bad P A B).card = P.card := by
    rw [bad,← sum_boole,test,← sum_add_distrib]
    refine (sum_congr rfl (g := fun _ => (1:ℤ)) ?_).trans (by simp)
    intro p _
    change symbol p m A B + _ = 1
    split
    · rename_i hd; rw [symbol_zero hd, zero_add]
    · rename_i hd; rw [symbol_good e hd,add_zero]
  have h' : (P.card:ℤ) ≤ 2 * test P m (A,B) := by omega
  nlinarith [sq_le_sq' (show -(2*test P m (A,B)) ≤ (P.card:ℤ) by omega) h']

theorem coincident_pair (hf : Few s P K) (ha : A ∈ s) (hb : B ∈ s) :
    (∑ t ∈ P ×ˢ P, if label t.1 t.2 A = label t.1 t.2 B then (1:ℤ) else 0)
      ≤ (if A=B then (P.card:ℤ)^2 else 0) + (K:ℤ)^2 := by
  by_cases h : A=B
  · subst B
    simp only [if_true, sum_const,card_product,nsmul_eq_mul,mul_one,← sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [if_neg h,zero_add,sum_boole]
  have hs : ((P ×ˢ P).filter fun t => label t.1 t.2 A = label t.1 t.2 B) ⊆
      (bad P A B) ×ˢ (bad P A B) := by
    intro t ht
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    obtain ⟨hp,hq⟩ := mem_product.mp ht
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hp,slope_dvd (congrArg Prod.fst he)⟩,
      mem_filter.mpr ⟨hq,slope_dvd (congrArg Prod.snd he)⟩⟩
  have hl := card_le_card hs
  rw [card_product] at hl
  have hh := hf A ha B hb h
  rw [sq]
  exact_mod_cast hl.trans (Nat.mul_le_mul hh hh)

theorem sum_coincidences (hf : Few s P K) :
    ∑ t ∈ P ×ˢ P, coincidences s (label t.1 t.2) ≤
      (s.card:ℤ)*(P.card:ℤ)^2 + (s.card:ℤ)^2*(K:ℤ)^2 := by
  unfold coincidences
  rw [sum_comm]
  have hh (A : Bag) (ha : A ∈ s) :
      (∑ t ∈ P ×ˢ P, ∑ B ∈ s,
        if label t.1 t.2 A = label t.1 t.2 B then (1:ℤ) else 0)
        ≤ (P.card:ℤ)^2 + (s.card:ℤ)*(K:ℤ)^2 := by
    rw [sum_comm]
    apply (sum_le_sum (fun B hb => coincident_pair hf ha hb)).trans
    simp [sum_add_distrib,ha]
  apply (sum_le_sum hh).trans
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem test_moment (hf : Few s P K) (hp : ∀ p ∈ P, p.val ≤ R) (m : ℤ) :
    ∑ z ∈ s ×ˢ s, (test P m z)^2 ≤
    R*((s.card:ℤ)*P.card^2 + (s.card:ℤ)^2*K^2) := by
  have hsq (z : Bag × Bag) : (test P m z)^2 =
      ∑ t ∈ P ×ˢ P, symbol t.1 m z.1 z.2 * symbol t.2 m z.1 z.2 := by
    rw [test,sq,sum_product, sum_mul]; simp only [mul_sum]
  simp only [hsq]
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_coincidences hf) (Int.natCast_nonneg R))
  rw [mul_sum]
  apply sum_le_sum
  intro t ht
  rw [sum_product]
  exact tensor_estimate (hp _ (mem_product.mp ht).1) (hp _ (mem_product.mp ht).2) s m

/-- Integer square-sieve bound for any family of off-diagonal determinant pairs
    with fixed signed quotient m. Neither primality nor maximality of d is used. -/
theorem square_sieve (hf : Few s P K) (hp : ∀ p ∈ P, p.val ≤ R) (hk : 2*K ≤ P.card)
    {F : Finset (Bag × Bag)} (hs : F ⊆ s ×ˢ s)
    (he : ∀ z ∈ F, z.1 ≠ z.2 ∧ ∃ d : ℕ, det z.1 z.2 = m*d^2) :
    F.card * P.card^2 ≤ 4*R*(s.card*P.card^2+s.card^2*K^2) := by
  have h₁ : (F.card:ℤ)*P.card^2 ≤ 4*∑ z ∈ F, (test P m z)^2 := by
    rw [mul_sum,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    rintro ⟨A,B⟩ hz
    obtain ⟨hne,d,e⟩ := he (A,B) hz
    obtain ⟨ha,hb⟩ := mem_product.mp (hs hz)
    exact detected (hf A ha B hb hne) hk e
  have h₂ := sum_le_sum_of_subset_of_nonneg (f := fun z => (test P m z)^2)
    hs (fun z _ _ => sq_nonneg _)
  have hv := h₁.trans (mul_le_mul_of_nonneg_left (h₂.trans (test_moment hf hp m))
    (by decide : (0:ℤ) ≤ 4))
  rw [← mul_assoc] at hv
  exact_mod_cast hv

#print axioms square_sieve
end E307.PS

