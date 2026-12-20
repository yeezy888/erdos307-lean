import Relation

open Finset
namespace E307.PS

variable {x y : Bag × Bag} {A B C P Q S : Bag} {p q d H T J : ℕ}
  {F : Finset (Bag × Bag)}

/-! Positive rational gap for any proper subrectangle of the original solution. -/
theorem no_empty (he : mass P * mass Q = 1) : P.Nonempty ∧ Q.Nonempty := by
  simp only [nonempty_iff_ne_empty]
  constructor <;> rintro rfl <;> simp [mass] at he

def summand (z : ℕ × ℕ) : ℚ := 1/(z.1:ℚ) * (1/(z.2:ℚ))

theorem rect (P Q : Bag) : ∑ z ∈ P ×ˢ Q, summand z = mass P * mass Q := by
  rw [sum_product]
  unfold mass summand
  simp only [← Finset.mul_sum,← Finset.sum_mul]

theorem split_d (hd : Disjoint P Q) (ht : C ⊆ P ∪ Q) :
    D C = D (C ∩ P) * D (C ∩ Q) := by
  have he : (C ∩ P) ∪ (C ∩ Q) = C := by rw [← inter_union_distrib_left,inter_eq_left.mpr ht]
  have he' : Disjoint (C ∩ P) (C ∩ Q) := hd.mono inter_subset_right inter_subset_right
  exact (congrArg D he.symm).trans (prod_union he')

/-- If a proper subcollection has product h, some omitted prime is at most
    |P|*|Q|*h. Use the positive rational gap of the smaller rectangle. -/
theorem cover_step (hp : Primes P) (hq : Primes Q) (he : mass P * mass Q = 1)
    (ht : C ⊆ P ∪ Q) (hc : P.card*Q.card ≤ H)
    (h : ∀ p ∈ (P ∪ Q) \ C, H*D C < p) :
    C = P ∪ Q := by
  let E := (P ×ˢ Q) \ ((C ∩ P) ×ˢ (C ∩ Q))
  have ht' : (C ∩ P) ×ˢ (C ∩ Q) ⊆ P ×ˢ Q := by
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
  have hle : ∀ z ∈ E, 0 < summand z ∧ (H:ℚ) * D C * summand z < 1 := by
    rintro ⟨i,j⟩ hz
    obtain ⟨hm,hx⟩ := mem_sdiff.mp hz
    obtain ⟨hi,hj⟩ := mem_product.mp hm
    have bi := (hp i hi).pos
    have bj := (hq j hj).pos
    have hl : H*D C < i*j := by
      by_cases hh : i ∈ C
      · have hj' : j ∉ C := fun hj' => hx (mem_product.mpr
          ⟨mem_inter.mpr ⟨hh,hi⟩,mem_inter.mpr ⟨hj',hj⟩⟩)
        exact (h j (mem_sdiff.mpr ⟨mem_union_right _ hj,hj'⟩)).trans_le
          (Nat.le_mul_of_pos_left _ bi)
      · exact (h i (mem_sdiff.mpr ⟨mem_union_left _ hi,hh⟩)).trans_le
          (Nat.le_mul_of_pos_right _ bj)
    change 0 < 1/(i:ℚ) * (1/(j:ℚ)) ∧ _
    constructor
    · positivity
    · change (H:ℚ) * D C * (1/(i:ℚ) * (1/(j:ℚ))) < 1
      field_simp
      exact_mod_cast hl
  have hsmall : (D C:ℚ) * (∑ z ∈ E, summand z) < 1 := by
    apply lt_of_mul_lt_mul_left _ hH.le
    rw [mul_one,←mul_assoc,Finset.mul_sum]
    have hh := Finset.sum_lt_sum (s := E) (g := fun _ => (1:ℚ))
      (fun i hi => (hle i hi).2.le) (hE.imp fun i hi => ⟨hi,(hle i hi).2⟩)
    refine hh.trans_le ?_
    simp only [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hk
  have hlarge := mul_pos hd (sum_pos (fun z hz => (hle z hz).1) hE)
  have heq : (∑ z ∈ E, summand z) + mass (C ∩ P) * mass (C ∩ Q) = 1 := by
    rw [← rect, sum_sdiff ht', rect, he]
  have hmul : (D C:ℚ) * (mass (C ∩ P) * mass (C ∩ Q)) =
      ((N (C ∩ P) * N (C ∩ Q) : ℕ):ℚ) := by
    rw [split_d (separated hp hq he) ht, Nat.cast_mul, Nat.cast_mul,
      ← ratio (hp.sub inter_subset_right), ← ratio (hq.sub inter_subset_right)]
    ring
  have hsum := congrArg (fun r : ℚ => (D C:ℚ)*r) heq
  simp only [mul_add,hmul,mul_one] at hsum
  have h₁ : N (C ∩ P) * N (C ∩ Q) < D C := by
    exact_mod_cast (show ((N (C ∩ P) * N (C ∩ Q) : ℕ):ℚ) < D C by linarith)
  have h₂ : D C < N (C ∩ P) * N (C ∩ Q) + 1 := by
    exact_mod_cast (show (D C:ℚ) < ((N (C ∩ P)*N (C ∩ Q):ℕ):ℚ)+1 by linarith)
  omega


/-- Stop as soon as a partial product reaches the stipulated lower bound. -/
theorem first_crossing (ht : 1 < T) (h : T ≤ D P)
    (hb : ∀ p ∈ P, p ≤ H) : ∃ A ⊆ P, T ≤ D A ∧ D A ≤ T * H := by
  let s := P.powerset.filter fun A => T ≤ D A
  have hn : s.Nonempty := ⟨P,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h⟩⟩
  obtain ⟨A,ha,hm⟩ := exists_min_image s Finset.card hn
  obtain ⟨ha,he⟩ := mem_filter.mp ha
  have ha' := mem_powerset.mp ha
  refine ⟨A,ha',he,?_⟩
  obtain ⟨p,hp⟩ : A.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    rintro rfl
    simp [D] at he; omega
  have hl : D (A.erase p) < T := by
    by_contra! hu
    have h₀ := hm (A.erase p) (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans ha'),hu⟩)
    exact (not_lt_of_ge h₀) (card_erase_lt_of_mem hp)
  rw [← splitD hp]
  exact Nat.mul_le_mul hl.le (hb _ (ha' hp))

def Bridge (x : Bag × Bag) (T : ℕ) :=
  ∃ p ∈ x.1, ∃ A ⊆ x.2, T ≤ D A ∧ D A * T ≤ p

def core (P : Bag) (T : ℕ) := P.filter (fun p => p < T)

theorem core_small (hn : ¬ Bridge x T) (ht : 1 < T) (hp : p ∈ x.1)
    (hb : T^3 ≤ p) : D (core x.2 T) < T := by
  by_contra! he
  obtain ⟨A,ha,hl,hu⟩ := first_crossing ht he
    (fun _ h => (mem_filter.mp h).2.le : ∀ i ∈ core x.2 T, i ≤ T)
  exact hn ⟨p,hp,A,ha.trans (filter_subset _ _),hl,
    (Nat.mul_le_mul_right T hu).trans (by rw [← sq,← pow_succ];exact hb)⟩

theorem singles (hn : ¬ Bridge x T) (hp : p ∈ x.1)
    (hq : q ∈ x.2) (hl : T ≤ q) : p < q*T := by
  by_contra! h
  exact hn ⟨p,hp,{q},singleton_subset_iff.mpr hq,
    by simpa [D] using hl,by simpa [D] using h⟩

theorem light_primes (hx : Sol x) (ht : 1 < T) (hj : 0 < J)
    (hc : x.1.card*x.2.card ≤ J^2) (hb : T ≤ D x.2)
    (hn : ¬ Bridge x T) (hm : ¬ Bridge x.swap T) (hp : p ∈ x.1) :
    p ≤ J^2*T^4 := by
  by_contra! h
  have h₁ : T^3 ≤ p := by
    calc
      _ ≤ T^4 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ _ := (Nat.le_mul_of_pos_left _ (Nat.pow_pos hj)).trans h.le
  have h₂ := core_small hn ht hp h₁
  obtain ⟨q,hq,hq'⟩ : ∃ q ∈ x.2, T ≤ q := by
    by_contra! he
    have e : core x.2 T = x.2 := filter_eq_self.mpr he
    rw [e] at h₂; omega
  have h₃ : J^2*T^3 < q := by
    apply Nat.lt_of_mul_lt_mul_right (a := T)
    rw [mul_assoc,← pow_succ]
    exact h.trans (singles hn hp hq hq')
  have h₄ : T^3 ≤ q := (Nat.le_mul_of_pos_left _ (Nat.pow_pos hj)).trans h₃.le
  have h₅ : D (core x.1 T) < T := core_small hm ht hq h₄
  let C := core (x.1 ∪ x.2) T
  have hs : C ⊆ x.1 ∪ x.2 := filter_subset _ _
  have he : D C = D (core x.1 T)*D (core x.2 T) := by
    rw [split_d (separated hx.1 hx.2.1 hx.2.2) hs]
    have e₁ : C ∩ x.1 = core x.1 T := by ext i; simp [C,core]; tauto
    have e₂ : C ∩ x.2 = core x.2 T := by ext i; simp [C,core]; tauto
    rw [e₁,e₂]
  have hu : D C ≤ T^2 := by rw [he,sq];exact Nat.mul_le_mul h₅.le h₂.le
  have e : C = x.1 ∪ x.2 := by
    apply cover_step hx.1 hx.2.1 hx.2.2 hs hc
    intro i hi
    obtain ⟨hi,ho⟩ := mem_sdiff.mp hi
    have hi' : T ≤ i := le_of_not_gt (fun hl => ho (mem_filter.mpr ⟨hi,hl⟩))
    refine lt_of_le_of_lt (Nat.mul_le_mul_left (J^2) hu) ?_
    apply Nat.lt_of_mul_lt_mul_right (a := T)
    rw [mul_assoc,← pow_succ]
    rcases mem_union.mp hi with hi | hi
    · exact h₃.trans (singles hm hq hi hi')
    · have h' : J^2*T^3 ≤ p := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
        (by omega : 0 < T) (by decide : 3 ≤ 4))).trans h.le
      exact h'.trans_lt (singles hn hp hi hi')
  have hq'' : q ∈ C := e.symm ▸ (mem_union_right x.1 hq)
  exact (Nat.not_lt_of_le hq') (mem_filter.mp hq'').2

#print axioms light_primes
end E307.PS

