import LayerBox

open Finset
namespace E307.PS

variable {A B S : Bag} {s t : Finset Bag} {c : ℤ}
  {p q : Aux} {U V T J R K z : ℕ} {P : Finset Aux}

variable {F : Finset (Bag × Bag)}

set_option maxHeartbeats 800000
variable {L : Finset Bag} {a b X : ℕ}


theorem layer_partition (hT : 3 ≤ T) (hd : D S ≤ T^6)
    (hp : ∀ p ∈ S, p ≤ T^4) :
    ∃ A ⊆ S, D A ≤ T^4 ∧ D (S \ A) ≤ T^4 := by
  have h₀ : 1 < T^2 := by nlinarith
  by_cases h : D S < T^2
  · refine ⟨∅,empty_subset _,?_,?_⟩
    · simp only [D,prod_empty]
      exact Nat.pow_pos (by omega : 0 < T)
    · rw [sdiff_empty]
      exact h.le.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have he : ∃ A ⊆ S, T^2 ≤ D A ∧ D A ≤ T^4 := by
    by_cases hh : ∀ p ∈ S, p ≤ T^2
    · obtain ⟨A,hA,h₁,h₂⟩ := first_crossing h₀ (le_of_not_gt h) hh
      exact ⟨A,hA,h₁,h₂.trans (le_of_eq (by ring))⟩
    push Not at hh
    obtain ⟨p,hp',ht⟩ := hh
    exact ⟨{p},singleton_subset_iff.mpr hp',by simpa [D] using ht.le,by simpa [D] using hp p hp'⟩
  obtain ⟨A,hA,h₁,h₂⟩ := he
  refine ⟨A,hA,h₂,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < T^2)
  rw [←pow_add]
  rw [split_prod hA] at hd
  exact (Nat.mul_le_mul_right _ h₁).trans hd

def Decomposes (T : ℕ) (c : ℤ) (J U V : ℕ) (S : Bag) :=
  U ≤ 2*T^4 ∧ V ≤ 2*T^4 ∧ U*V ≤ 4*T^6 ∧ U ≤ 2^J ∧ V ≤ 2^J ∧
    ∃ A ⊆ S, D A ≤ U ∧ D (S \ A) ≤ V ∧ Fits c J (A,S \ A)

theorem layer_boxes (hT : 3 ≤ T) (hj : 0 < J) (hu : 2*T^6 ≤ 2^J)
    (hc : c.natAbs ≤ J) (h : Layer c (T^6) S) (hp : ∀ p ∈ S, p ≤ T^4) :
    ∃ i ∈ dyadic J, ∃ j ∈ dyadic J, Decomposes T c J (2*(2^i)) (2*(2^j)) S := by
  have ht : T^6 ≤ 2^J := by omega
  have hl : T^4 ≤ T^6 := Nat.pow_le_pow_right (by omega) (by decide)
  obtain ⟨A,ha,h₁,h₂⟩ := layer_partition hT h.2.1 hp
  obtain ⟨i,hi,hi₁,hi₂⟩ := dyadic_scale (posD (h.1.sub ha)) (h₁.trans (hl.trans ht))
  obtain ⟨j,hj',hj₁,hj₂⟩ := dyadic_scale (posD (h.1.sub sdiff_subset)) (h₂.trans (hl.trans ht))
  have e₁ := Nat.mul_le_mul_left 2 (hi₁.trans h₁)
  have e₂ := Nat.mul_le_mul_left 2 (hj₁.trans h₂)
  refine ⟨i,hi,j,hj',e₁,e₂,?_,e₁.trans ((Nat.mul_le_mul_left 2 hl).trans hu),
    e₂.trans ((Nat.mul_le_mul_left 2 hl).trans hu),A,ha,hi₂.le,hj₂.le,fitted_split hj ht hc h ha⟩
  calc
    _ = 4*(2^i*2^j) := by ring
    _ ≤ 4*(D A*D (S \ A)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hi₁ hj₁)
    _ ≤ _ := by rw [←split_prod ha]; exact Nat.mul_le_mul_left 4 h.2.1

theorem layer_small (hT : 3 ≤ T) (hj : 0 < J) (hu : 2*T^6 ≤ 2^J)
    (hc : c.natAbs ≤ J)
    (hf : ∀ S ∈ L, Layer c (T^6) S ∧ ∀ p ∈ S, p ≤ T^4) :
    L.card ≤ (J+1)^2*(6408*J^4*T^5) := by
  classical
  have h₀ : T ≤ 2^J := by
    have h₁ : T ≤ T^6 := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < T) (by decide : 1 ≤ 6)
    omega
  let f (i : ℕ × ℕ) := L.filter (Decomposes T c J (2*(2^i.1)) (2*(2^i.2)))
  rw [show (J+1)^2 = (dyadic J ×ˢ dyadic J).card by simp [dyadic,sq]]
  apply cover_count (f:=f)
  · intro S hS
    obtain ⟨i,hi,j,hj',he⟩ := layer_boxes hT hj hu hc (hf S hS).1 (hf S hS).2
    exact ⟨(i,j),mem_product.mpr ⟨hi,hj'⟩,mem_filter.mpr ⟨hS,he⟩⟩
  · rintro ⟨i,j⟩ _
    rcases (f (i,j)).eq_empty_or_nonempty with he | ⟨S,hS⟩
    · simp [he]
    obtain ⟨_,h₁,h₂,h₃,h₄,h₅,_⟩ := mem_filter.mp hS
    let U := 2*(2^i)
    let V := 2*(2^j)
    let FF := (pool U ×ˢ pool V).filter (Fits c J)
    have hcard : (f (i,j)).card ≤ FF.card := by
      apply card_le_card_of_surjOn (fun z => z.1 ∪ z.2)
      intro B hb
      obtain ⟨hB,_,_,_,_,_,A,ha,ha',hb',fit⟩ := mem_filter.mp hb
      have hp := (hf _ hB).1.1
      exact ⟨(A,B \ A),mem_filter.mpr ⟨mem_product.mpr ⟨pool_mem (hp.sub ha) ha',
        pool_mem (hp.sub sdiff_subset) hb'⟩,fit⟩,union_sdiff_of_subset ha⟩
    exact hcard.trans (layer_box_bound hT hj h₀ h₁ h₂ h₃ (by unfold U;positivity : 0 < U)
      (by unfold V;positivity : 0 < V) h₄ h₅ (filter_subset _ _) (fun _ h => (mem_filter.mp h).2))

#print axioms layer_small
end E307.PS

