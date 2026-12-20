import Cycles

open Finset
namespace E307.Shift
variable {A B S T : Bag} {a b d p n m K J u c : ℕ} {w : ℕ → ℕ}
variable {z : ℤ} {X L H : ℕ}


/-! Divisors of the whole support. This estimate has no shift term. -/
variable {P Q : Bag}

theorem no_empty (he : mass P * mass Q = 1) : P.Nonempty ∧ Q.Nonempty := by
  simp only [nonempty_iff_ne_empty]
  constructor <;> rintro rfl <;> simp [mass] at he

def summand (z : ℕ × ℕ) : ℚ := 1/(z.1:ℚ) * (1/(z.2:ℚ))

theorem rect (P Q : Bag) : ∑ z ∈ P ×ˢ Q, summand z = mass P * mass Q := by
  rw [sum_product]
  unfold mass summand
  simp only [← Finset.mul_sum,← Finset.sum_mul]

theorem split_d (hd : Disjoint P Q) (ht : T ⊆ P ∪ Q) :
    D T = D (T ∩ P) * D (T ∩ Q) := by
  have he : (T ∩ P) ∪ (T ∩ Q) = T := by rw [← inter_union_distrib_left,inter_eq_left.mpr ht]
  have he' : Disjoint (T ∩ P) (T ∩ Q) := hd.mono inter_subset_right inter_subset_right
  exact (congrArg D he.symm).trans (prod_union he')

/-- If a proper subcollection has product h, some omitted prime is at most
    |P|*|Q|*h. Use the positive rational gap of the smaller rectangle. -/
theorem cover_step (hp : Primes P) (hq : Primes Q) (he : mass P * mass Q = 1)
    (ht : T ⊆ P ∪ Q) (hc : P.card*Q.card ≤ H)
    (h : ∀ p ∈ (P ∪ Q) \ T, H*D T < p) :
    T = P ∪ Q := by
  let E := (P ×ˢ Q) \ ((T ∩ P) ×ˢ (T ∩ Q))
  have ht' : (T ∩ P) ×ˢ (T ∩ Q) ⊆ P ×ˢ Q := by
    intro z hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp hz
    exact mem_product.mpr ⟨(mem_inter.mp h₁).2,(mem_inter.mp h₂).2⟩
  have hpos : Primes (P ∪ Q) := fun i hi => (mem_union.mp hi).elim (hp i) (hq i)
  have hd := posD' (hpos.sub ht)
  obtain ⟨⟨p,hp'⟩,⟨q,hq'⟩⟩ := no_empty he
  by_contra hne
  have hE : E.Nonempty := by
    obtain ⟨r,hr,hnt⟩ := (ssubset_iff_of_subset ht).mp (Finset.ssubset_iff_subset_ne.mpr ⟨ht,hne⟩)
    rcases mem_union.mp hr with h₁ | h₂
    · exact ⟨(r,q),mem_sdiff.mpr ⟨mem_product.mpr ⟨h₁,hq'⟩,fun hh =>
        hnt (mem_inter.mp (mem_product.mp hh).1).1⟩⟩
    · exact ⟨(p,r),mem_sdiff.mpr ⟨mem_product.mpr ⟨hp',h₂⟩,fun hh =>
        hnt (mem_inter.mp (mem_product.mp hh).2).1⟩⟩
  have hk : E.card ≤ H := le_trans (card_le_card (sdiff_subset : E ⊆ P ×ˢ Q)) (by
    rw [card_product]; exact hc)
  have hH : (0:ℚ) < H := by exact_mod_cast (card_pos.mpr hE).trans_le hk
  have hle : ∀ z ∈ E, 0 < summand z ∧ (H:ℚ) * D T * summand z < 1 := by
    rintro ⟨i,j⟩ hz
    obtain ⟨hm,hx⟩ := mem_sdiff.mp hz
    obtain ⟨hi,hj⟩ := mem_product.mp hm
    have bi := (hp i hi).pos
    have bj := (hq j hj).pos
    have hl : H*D T < i*j := by
      by_cases hh : i ∈ T
      · have hj' : j ∉ T := fun hj' => hx (mem_product.mpr
          ⟨mem_inter.mpr ⟨hh,hi⟩,mem_inter.mpr ⟨hj',hj⟩⟩)
        exact (h j (mem_sdiff.mpr ⟨mem_union_right _ hj,hj'⟩)).trans_le
          (Nat.le_mul_of_pos_left _ bi)
      · exact (h i (mem_sdiff.mpr ⟨mem_union_left _ hi,hh⟩)).trans_le
          (Nat.le_mul_of_pos_right _ bj)
    change 0 < 1/(i:ℚ) * (1/(j:ℚ)) ∧ _
    constructor
    · positivity
    · change (H:ℚ) * D T * (1/(i:ℚ) * (1/(j:ℚ))) < 1
      field_simp
      exact_mod_cast hl
  have hsmall : (D T:ℚ) * (∑ z ∈ E, summand z) < 1 := by
    apply lt_of_mul_lt_mul_left _ hH.le
    rw [mul_one,←mul_assoc,Finset.mul_sum]
    have hh := Finset.sum_lt_sum (s := E) (g := fun _ => (1:ℚ))
      (fun i hi => (hle i hi).2.le) (hE.imp fun i hi => ⟨hi,(hle i hi).2⟩)
    refine hh.trans_le ?_
    simp only [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hk
  have hlarge := mul_pos hd (sum_pos (fun z hz => (hle z hz).1) hE)
  have heq : (∑ z ∈ E, summand z) + mass (T ∩ P) * mass (T ∩ Q) = 1 := by
    rw [← rect, sum_sdiff ht', rect, he]
  have hmul : (D T:ℚ) * (mass (T ∩ P) * mass (T ∩ Q)) =
      ((N (T ∩ P) * N (T ∩ Q) : ℕ):ℚ) := by
    rw [split_d (separated hp hq he) ht, Nat.cast_mul, Nat.cast_mul,
      ← ratio (hp.sub inter_subset_right), ← ratio (hq.sub inter_subset_right)]
    ring
  have hsum := congrArg (fun r : ℚ => (D T:ℚ)*r) heq
  simp only [mul_add,hmul,mul_one] at hsum
  have h₁ : N (T ∩ P) * N (T ∩ Q) < D T := by
    exact_mod_cast (show ((N (T ∩ P) * N (T ∩ Q) : ℕ):ℚ) < D T by linarith)
  have h₂ : D T < N (T ∩ P) * N (T ∩ Q) + 1 := by
    exact_mod_cast (show (D T:ℚ) < ((N (T ∩ P)*N (T ∩ Q):ℕ):ℚ)+1 by linarith)
  omega

theorem flex_union (hp : Primes P) (hq : Primes Q) (he : mass P * mass Q = 1)
    (hc : P.card * Q.card ≤ H) (u : ℕ) : Flex (P ∪ Q) u H := by
  obtain ⟨T,ht,hf,hm⟩ := get_flex (S := P ∪ Q)
    (fun i hi => (mem_union.mp hi).elim (hp i) (hq i)) u H
  exact cover_step hp hq he ht hc hm ▸ hf

#print axioms flex_union
end E307.Shift

