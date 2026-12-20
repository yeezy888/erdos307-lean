import Gap

open Finset
namespace E307.PS

variable {x y : Bag × Bag} {A B C P Q S : Bag} {p q d H T J : ℕ}
  {F : Finset (Bag × Bag)}

variable {n r s W : ℕ}

def radius (i : ℕ) := 2^(i+2)
def dyadic (J : ℕ) := range (J+1)

theorem dyadic_scale (hn : 0 < n) (hu : n ≤ 2^J) :
    ∃ i ∈ dyadic J, 2^i ≤ n ∧ n < 2*(2^i) := by
  refine ⟨Nat.log 2 n,mem_range.mpr ?_,Nat.pow_log_le_self 2 hn.ne',?_⟩
  · exact Nat.lt_succ_of_le ((Nat.log_mono_right hu).trans (Nat.log_pow (b:=2) (by decide) J).le)
  · rw [mul_comm,← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _

theorem square_scale (hn : 0 < n) (hu : n ≤ 2^J) :
    ∃ i ∈ dyadic J, 3 ≤ radius i ∧ n ≤ (radius i)^2 ∧ (radius i)^2 ≤ 16*n := by
  obtain ⟨i,hi,hl,hr⟩ := dyadic_scale hn hu
  have hl' : 2^(i/2*2) ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i/2*2 ≤ i)).trans hl
  refine ⟨i/2, mem_range.mpr (lt_of_le_of_lt (Nat.div_le_self _ _) (mem_range.mp hi)),?_,?_,?_⟩
  · unfold radius
    exact le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_right (by decide) (by omega))
  · unfold radius
    rw [←pow_mul]
    rw [mul_comm,← pow_succ] at hr
    exact hr.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · unfold radius
    rw [←pow_mul,show (i/2+2)*2 = 4 + i/2*2 by omega,pow_add]
    exact Nat.mul_le_mul_left _ hl'

/-- A first crossing at T^22 already suffices for the two-factor split. -/
theorem split_side (ht : 1 < T) (hj : 0 < J)
    (ha : D P ≤ T^48) (hl : ∀ p ∈ P, p ≤ J^2*T^4) :
    ∃ A ⊆ P, D A ≤ J^2*T^26 ∧ D (P \ A) ≤ J^2*T^26 := by
  have hu : T^26 ≤ J^2*T^26 := Nat.le_mul_of_pos_left _ (Nat.pow_pos hj)
  by_cases hb : T^22 ≤ D P
  · obtain ⟨A,hA,h₁,h₂⟩ := first_crossing (by exact one_lt_pow₀ ht (by decide)) hb hl
    refine ⟨A,hA,h₂.trans (by exact le_of_eq (by ring)),?_⟩
    apply le_trans _ hu
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < T^22)
    rw [← pow_add]
    rw [split_prod hA] at ha
    exact le_trans (Nat.mul_le_mul_right _ h₁) ha
  · refine ⟨∅,empty_subset _,?_,?_⟩
    · simp only [D,prod_empty]
      exact le_trans (Nat.pow_pos (by omega : 0 < T)) hu
    · rw [sdiff_empty]
      exact le_trans (lt_of_not_ge hb).le ((Nat.pow_le_pow_right (by omega) (by decide)).trans hu)

def Scales (T J r s W : ℕ) :=
  3 ≤ r ∧ 3 ≤ s ∧ r^2 ≤ 2^J ∧ s^2 ≤ 2^J ∧ 0 < W ∧
  r ≤ 4*J*T^13 ∧ s ≤ 4*J*T^13 ∧ r*s ≤ 16*T^24 ∧
  T^19 ≤ 2*W ∧ W ≤ J^2*T^23

theorem upper_radius (hu : r^2 ≤ 16*n) (hb : n ≤ J^2*T^26) :
    r ≤ 4*J*T^13 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  exact (hu.trans (Nat.mul_le_mul_left 16 hb)).trans (by exact le_of_eq (by ring))

theorem upper_product {v : ℕ} (hu : r^2 ≤ 16*n) (hv : s^2 ≤ 16*v)
    (hh : n*v ≤ T^48) : r*s ≤ 16*T^24 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow]
  calc
    _ ≤ 16*n*(16*v) := Nat.mul_le_mul hu hv
    _ = 16^2 * (n*v) := by ring
    _ ≤ 16^2 * (T^48) := Nat.mul_le_mul_left _ hh
    _ = _ := by ring

noncomputable def pool (Y : ℕ) : Finset Bag := by
  classical
  exact ((range (Y+1)).powerset).filter (fun A => Primes A ∧ D A ≤ Y)

theorem pool_ok (Y : ℕ) : Sample (pool Y) Y := by
  classical
  exact fun _ h => (mem_filter.mp h).2

theorem pool_mem (h : Primes A) (hu : D A ≤ n) : A ∈ pool n := by
  classical
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,h,hu⟩
  intro p hp
  exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_dvd (posD h) (dvdD hp)).trans hu))

noncomputable def box (r s W : ℕ) :=
  allInc (pool (r^2)) (pool (s^2)) (Ico W (2*W)) target

def Represents (x : Bag × Bag) (r s W : ℕ) :=
  ∃ z ∈ box r s W, D x.1 = D z.2.1 * D z.2.2

theorem represent (hx : Sol x) (ha : A ⊆ x.1) (hb : B ⊆ x.2)
    (hu : D A ≤ r^2) (hv : D (x.1 \ A) ≤ s^2) (hd : W ≤ D B) (he : D B < 2*W) :
    Represents x r s W := by
  have hc := other_unit hx hb
  have hm := hc
  rw [split_prod ha] at hm
  obtain ⟨h₁,h₂⟩ := Nat.coprime_mul_iff_left.mp hm
  refine ⟨⟨D B,A,x.1 \ A⟩, mem_sigma.mpr ⟨mem_Ico.mpr ⟨hd,he⟩,?_⟩,split_prod ha⟩
  apply mem_filter.mpr
  refine ⟨mem_product.mpr ⟨mem_filter.mpr ⟨pool_mem (hx.1.sub ha) hu,h₁⟩,
    mem_filter.mpr ⟨pool_mem (hx.1.sub sdiff_subset) hv,h₂⟩⟩,?_⟩
  change residue (D B) A = target (D B) - residue (D B) (x.1 \ A)
  rw [eq_sub_iff_add_eq,← res_split hx.1 ha hc]
  exact prescribed hx hb

theorem represented_le (h : ∀ x ∈ F, Sol x ∧ Represents x r s W) :
    F.card ≤ (box r s W).card := by
  let g := fun x : Bag × Bag => D x.1
  let f : Event → ℕ := fun z => D z.2.1 * D z.2.2
  have hi : Set.InjOn g F := fun x hx y hy e => sol_inj (h x hx).1 (h y hy).1 e
  rw [← card_image_of_injOn hi]
  apply le_trans _ (card_image_le (s:=box r s W) (f:=f))
  apply card_le_card
  intro n hn
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
  obtain ⟨z,hz,he⟩ := (h _ hx).2
  exact mem_image.mpr ⟨z,hz,he.symm⟩

end E307.PS

