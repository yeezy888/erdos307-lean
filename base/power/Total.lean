import Large

open Finset
namespace E307.PS

variable {x y : Bag × Bag} {A B C P Q S : Bag} {p q d H T J : ℕ}
  {F : Finset (Bag × Bag)}

/-! No fixed sum, difference, support size, or factorization pattern is assumed. -/

theorem tiny_bound (hf : ∀ x ∈ F, Sol x ∧ D x.1 < H) :
    F.card ≤ H := by
  rw [← card_range H]
  apply card_le_card_of_injOn (fun x => D x.1)
  · exact fun x hx => mem_range.mpr (hf x hx).2
  · exact fun x hx y hy h => sol_inj (hf x hx).1 (hf y hy).1 h

theorem by_flip {R : (Bag × Bag) → Prop} {n : ℕ}
    (h : ∀ G : Finset (Bag × Bag), (∀ x ∈ G, R x) → G.card ≤ n)
    (hf : ∀ x ∈ F, R x.swap) : F.card ≤ n := by
  rw [← card_image_of_injOn (s:=F) Prod.swap_injective.injOn]
  apply h
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact hf _ hy

theorem split_count {R : (Bag × Bag) → Prop} {m n : ℕ}
    (h₁ : ∀ G ⊆ F, (∀ x ∈ G, R x) → G.card ≤ m)
    (h₂ : ∀ G ⊆ F, (∀ x ∈ G, ¬ R x) → G.card ≤ n) :
    F.card ≤ m+n := by
  classical
  rw [← card_filter_add_card_filter_not (s:=F) R]
  exact Nat.add_le_add (h₁ _ (filter_subset _ _) fun _ h => (mem_filter.mp h).2)
    (h₂ _ (filter_subset _ _) fun _ h => (mem_filter.mp h).2)

theorem total_pre (ht : 1 < T) (hj : 0 < J) (hu : 16*T^48 ≤ 2^J)
    (hf : ∀ x ∈ F, Bounded x T) :
    F.card ≤ T^19 + (T^19 + ((J+1)^2*(6*T^47) +
      ((J+1)^2*(6*T^47) + (J+1)^3*(2^29 * J^5 * T^47)))) := by
  have hu' := (Nat.le_mul_of_pos_left (T^48) (by decide : 0 < 16)).trans hu
  apply split_count (R := fun x => D x.1 < T^19)
  · exact fun _ hs h => tiny_bound fun x hx => ⟨(hf x (hs hx)).1,h x hx⟩
  intro G hg h₁
  apply split_count (R := fun x => D x.2 < T^19)
  · intro L hl h₂
    exact by_flip (R := fun x => Sol x ∧ D x.1 < T^19) (fun _ h => tiny_bound h)
      fun x hx => ⟨(hf x (hg (hl hx))).1.flip,h₂ x hx⟩
  intro L hl h₂
  apply split_count (R := fun x => Bridge x T)
  · exact fun _ hs h => large_bound ht hu' fun x hx => ⟨hf x (hg (hl (hs hx))),h x hx⟩
  intro M hm h₃
  apply split_count (R := fun x => Bridge x.swap T)
  · intro Z hz h₄
    exact by_flip (R := fun x => Bounded x T ∧ Bridge x T) (fun _ h => large_bound ht hu' h)
      fun x hx => ⟨(hf x (hg (hl (hm (hz hx))))).flip,h₄ x hx⟩
  intro Z hz h₄
  apply smooth_bound ht hj hu
  exact fun x hx => ⟨hf x (hg (hl (hm (hz hx)))),le_of_not_gt (h₁ x (hl (hm (hz hx)))),
    le_of_not_gt (h₂ x (hm (hz hx))),h₃ x (hz hx),h₄ x hx⟩

/-- Explicit height T^48 version. The degree of the logarithmic loss is eight. -/
theorem total (ht : 1 < T) (hj : 0 < J) (hu : 16*T^48 ≤ 2^J)
    (hf : ∀ x ∈ F, Bounded x T) :
    F.card ≤ 2^33 * J^8 * T^47 := by
  apply (total_pre ht hj hu hf).trans
  have h₁ : T^19 ≤ J^8*T^47 := by
    exact (Nat.pow_le_pow_right (by omega : 0 < T) (by decide : 19 ≤ 47)).trans
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos hj))
  have h₂ : (J+1)^2*(6*T^47) ≤ 24*J^8*T^47 := by
    calc
      _ ≤ (2*J)^2*(6*T^47) := by gcongr;omega
      _ = 24*J^2*T^47 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hj (by decide)))
  have h₃ : (J+1)^3*(2^29 * J^5 * T^47) ≤ 2^32*J^8*T^47 := by
    calc
      _ ≤ (2*J)^3*(2^29*J^5*T^47) := by gcongr;omega
      _ = _ := by ring
  apply le_trans (Nat.add_le_add h₁ (Nat.add_le_add h₁ (Nat.add_le_add h₂ (Nat.add_le_add h₂ h₃))))
  calc
    _ = (50+2^32)*J^8*T^47 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

#print axioms total
end E307.PS

