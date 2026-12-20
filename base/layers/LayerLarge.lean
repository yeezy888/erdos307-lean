import LayerSmall

open Finset
namespace E307.PS

variable {A B S : Bag} {s t : Finset Bag} {c : ℤ}
  {p q : Aux} {U V T J R K z : ℕ} {P : Finset Aux}

variable {F : Finset (Bag × Bag)}

set_option maxHeartbeats 800000
variable {L : Finset Bag} {a b X : ℕ}


/-! A large last prime is recovered from its complement and the square root.
    The only zero coefficient for squarefree numbers is the singleton at c=0. -/
theorem coef_nonzero (ha : Primes A) (he : c ≠ 0 ∨ A.Nonempty) :
    (N A:ℤ) + c*D A ≠ 0 := by
  intro hh
  have hd : D A ∣ N A := by
    apply Int.natCast_dvd_natCast.mp
    exact ⟨-c,by linarith⟩
  have heq : D A = 1 := by
    have h := (reduced ha).gcd_eq_one
    rwa [Nat.gcd_eq_left hd] at h
  rcases A.eq_empty_or_nonempty with h | ⟨p,hp⟩
  · subst A
    simp [D,N] at hh
    simp [hh] at he
  · have h := Nat.le_of_dvd (posD ha) (dvdD hp)
    have h₂ := (ha p hp).two_le
    omega

theorem peel_formula {p : ℕ} (h : Layer c X S) (hp : p ∈ S)
    (hz : (N S:ℤ)+c*D S=(z:ℤ)^2) :
    (N (S.erase p):ℤ)+c*D (S.erase p) ≠ 0 ∧
    ((N (S.erase p):ℤ)+c*D (S.erase p))*p + D (S.erase p) = (z:ℤ)^2 := by
  constructor
  · apply coef_nonzero (h.1.sub (erase_subset _ _))
    rcases h.2.2.1 with he | he
    · exact Or.inl he
    · right
      have hc := card_pos.mpr (show S.Nonempty from ⟨p,hp⟩)
      apply card_pos.mp
      rw [card_erase_of_mem hp]
      omega
  · have he := n_union h.1 (singleton_subset_iff.mpr hp)
    rw [sdiff_singleton_eq_erase,show N {p} = 1 by simp [N,D],show D {p} = p by simp [D]] at he
    rw [←hz,he,←splitD hp]
    push_cast
    ring

def LastCode (c : ℤ) (S : Bag) (j : ℕ × ℕ) :=
  ∃ p ∈ S, D (S.erase p) = j.1 ∧ (N S:ℤ)+c*D S = (j.2:ℤ)^2

theorem last_unique (ha : Layer c X A) (hb : Layer c X B) {j : ℕ × ℕ}
    (ea : LastCode c A j) (eb : LastCode c B j) : A = B := by
  obtain ⟨p,hp,h₁,h₂⟩ := ea
  obtain ⟨q,hq,h₃,h₄⟩ := eb
  have he := d_inj (ha.1.sub (erase_subset _ _)) (hb.1.sub (erase_subset _ _)) (h₁.trans h₃.symm)
  obtain ⟨_,hx⟩ := peel_formula ha hp h₂
  obtain ⟨hc,hy⟩ := peel_formula hb hq h₄
  rw [he] at hx
  have h : p=q := by exact_mod_cast mul_left_cancel₀ hc (add_right_cancel (hx.trans hy.symm))
  subst q
  exact d_inj ha.1 hb.1 (by rw [← splitD hp,← splitD hq,he])

theorem layer_large (hT : 3 ≤ T) (hj : 0 < J) (hu : 2*T^6 ≤ 2^J)
    (hc : c.natAbs ≤ J) (hf : ∀ S ∈ L, Layer c (T^6) S ∧ ∃ p ∈ S, T^4 < p) :
    L.card ≤ 2*J*T^5 := by
  classical
  let g := Icc 1 (T^2) ×ˢ Icc 1 (2*J*T^3)
  have hg : g.card*1 = 2*J*T^5 := by
    simp only [g,card_product,Nat.card_Icc,Nat.add_sub_cancel,mul_one];ring
  rw [←hg]
  apply cover_count (f:=fun j => L.filter (fun S => LastCode c S j))
  · intro S hS
    obtain ⟨⟨hp,hd,_,z,hz,e⟩,p,hp',hu'⟩ := hf S hS
    have ha : D (S.erase p) ≤ T^2 := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by omega : 0 < T) : 0 < T^4)
      rw [←pow_add]
      exact (Nat.mul_le_mul_left _ hu'.le).trans ((splitD hp').le.trans hd)
    have h₁ := root_bound hj (by omega : T^6 ≤ 2^J) hc hp hd e
    exact ⟨(D (S.erase p),z),mem_product.mpr ⟨mem_Icc.mpr ⟨posD (hp.sub (erase_subset _ _)),ha⟩,
      mem_Icc.mpr ⟨hz,h₁⟩⟩,mem_filter.mpr ⟨hS,p,hp',rfl,e⟩⟩
  · intro j _
    apply card_le_one.mpr
    intro A ha B hb
    obtain ⟨ha,ea⟩ := mem_filter.mp ha
    obtain ⟨hb,eb⟩ := mem_filter.mp hb
    exact last_unique (hf _ ha).1 (hf _ hb).1 ea eb

theorem layer_height (hT : 3 ≤ T) (hj : 0 < J) (hu : 2*T^6 ≤ 2^J)
    (hc : c.natAbs ≤ J) (hf : ∀ S ∈ L, Layer c (T^6) S) :
    L.card ≤ 2^15*J^6*T^5 := by
  classical
  let f (S : Bag) := ∀ p ∈ S, p ≤ T^4
  have h₁ : (L.filter f).card ≤ (J+1)^2*(6408*J^4*T^5) :=
    layer_small hT hj hu hc (fun S h => ⟨hf S (mem_filter.mp h).1,(mem_filter.mp h).2⟩)
  have h₂ : (L.filter (fun S => ¬ f S)).card ≤ 2*J*T^5 := by
    apply layer_large hT hj hu hc
    intro S h
    obtain ⟨hm,he⟩ := mem_filter.mp h
    unfold f at he
    push Not at he
    exact ⟨hf _ hm,he⟩
  rw [←card_filter_add_card_filter_not (s:=L) f]
  apply (Nat.add_le_add h₁ h₂).trans
  have h : J ≤ J^6 := by simpa using Nat.pow_le_pow_right hj (by decide : 1 ≤ 6)
  calc
    _ ≤ (2*J)^2*(6408*J^4*T^5)+2*J^6*T^5 := by
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))
    _ = 25634*J^6*T^5 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

#print axioms layer_height
end E307.PS

