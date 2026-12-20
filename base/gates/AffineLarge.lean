import AffineSmooth
open Finset
namespace E307.PS.Gate

variable {x y : Bag × Bag} {A B C P Q S : Bag} {p q d H T J : ℕ} {F : Finset (Bag × Bag)}
variable {k : Frame}

variable {U W : ℕ}

theorem skip_gate (hx : Good k J x) (hp : p ∈ x.1) (hs : S ⊆ x.2) (hd : D S = d) :
    residue d {p} + residue d (x.1.erase p) = center k d ∧
    residue d {p} * (p:ZMod (d^2)) = 1 := by
  subst d
  have ha := singleton_subset_iff.mpr hp
  have hc := cop_d hx hs
  have eq := res_split hx.1 ha hc
  rw [sdiff_singleton_eq_erase] at eq
  rw [split_prod ha] at hc
  have e := res_mul (Nat.coprime_mul_iff_left.mp hc).1
  rw [show D {p} = p by simp [D], show N {p} = 1 by simp [N,D],Nat.cast_one] at e
  exact ⟨eq.symm.trans (local_eq hx hs),e⟩

theorem lock_gate (hx : Good k J x) (hy : Good k J y) (hp : p ∈ x.1) (hq : q ∈ y.1)
    (ha : A ⊆ x.2) (hb : B ⊆ y.2) (h₁ : D A = d) (h₂ : D B = d)
    (he : D (x.1.erase p) = D (y.1.erase q))
    (hi : p/d^2 = q/d^2) : x = y := by
  have hf := d_inj (hx.1.sub (erase_subset _ _)) (hy.1.sub (erase_subset _ _)) he
  obtain ⟨h₃,h₄⟩ := skip_gate hx hp ha h₁
  obtain ⟨h₅,h₆⟩ := skip_gate hy hq hb h₂
  rw [hf] at h₃
  have hm := add_right_cancel (h₃.trans h₅.symm)
  rw [← hm] at h₆
  have heq : (p:ZMod (d^2)) = q := by
    calc
      _ = (residue d {p} * q) * p := by rw [h₆,one_mul]
      _ = (residue d {p} * p) * q := by ring
      _ = _ := by rw [h₄,one_mul]
  have hmod : p % d^2 = q % d^2 := (ZMod.natCast_eq_natCast_iff _ _ _).mp heq
  have hh := Nat.div_add_mod p (d^2)
  rw [hi,hmod,Nat.div_add_mod] at hh
  exact point_inj hx hy (by rw [← splitD hp,← splitD hq,he,hh])

theorem unique_gate (hx : Good k J x) (hy : Good k J y)
    {z : ℕ × ℕ × ℕ} (ex : Encodes x z) (ey : Encodes y z) : x = y := by
  obtain ⟨p,hp,A,hA,e₁,e₂,e₃⟩ := ex
  obtain ⟨q,hq,B,hB,f₁,f₂,f₃⟩ := ey
  exact lock_gate hx hy hp hq hA hB e₂ f₂ (e₁.trans f₁.symm) (e₃.trans f₃.symm)

theorem aff_large_pre (hu : 0 < U) (hw : 0 < W)
    (hf : ∀ x ∈ F, Limited k J x T ∧ LargeBox x U W) :
    F.card ≤ T^48/U * (W * (2*U/W^2+1)) := by
  classical
  let t := Icc 1 (T^48/U) ×ˢ (Ico W (2*W) ×ˢ range (2*U/W^2+1))
  have hc : t.card = T^48/U * (W * (2*U/W^2+1)) := by
    simp only [t,card_product,Nat.card_Icc,Nat.card_Ico,card_range,
      Nat.add_sub_cancel,show 2*W-W=W by omega]
  rw [← hc,← Nat.mul_one t.card]
  apply cover_count (f := fun z => F.filter (fun x => Encodes x z))
  · intro x hx
    obtain ⟨⟨hs,ha,_⟩,p,hp,h₁,h₂,B,hB,h₃,h₄⟩ := hf x hx
    have hk : D (x.1.erase p) ≤ T^48/U := by
      apply (Nat.le_div_iff_mul_le hu).mpr
      exact (Nat.mul_le_mul_left _ h₁).trans ((splitD hp).le.trans ha)
    have hi : p/(D B)^2 ≤ 2*U/W^2 :=
      Nat.div_le_div h₂.le (Nat.pow_le_pow_left h₃ _) (by positivity)
    refine ⟨(D (x.1.erase p),D B,p/(D B)^2),mem_product.mpr ⟨mem_Icc.mpr ⟨?_,hk⟩,
      mem_product.mpr ⟨mem_Ico.mpr ⟨h₃,h₄⟩,mem_range.mpr (Nat.lt_succ_of_le hi)⟩⟩,
      mem_filter.mpr ⟨hx,p,hp,B,hB,rfl,rfl,rfl⟩⟩
    exact posD (hs.1.sub (erase_subset _ _))
  · intro z _
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,ex⟩ := mem_filter.mp hx
    obtain ⟨hy,ey⟩ := mem_filter.mp hy
    exact unique_gate (hf x hx).1.1 (hf y hy).1.1 ex ey

theorem aff_large (ht : 1 < T) (hu : T^48 ≤ 2^J)
    (hf : ∀ x ∈ F, Limited k J x T ∧ Bridge x T) :
    F.card ≤ (J+1)^2 * (6*T^47) := by
  classical
  let f (z : ℕ × ℕ) := F.filter (fun x =>
    T ≤ 2*(2^z.2) ∧ (2^z.2)*T ≤ 2*(2^z.1) ∧ LargeBox x (2^z.1) (2^z.2))
  have hc : (dyadic J ×ˢ dyadic J).card = (J+1)^2 := by simp [dyadic,sq]
  rw [← hc]
  apply cover_count (f := f)
  · intro x hx
    obtain ⟨⟨hs,ha,hb⟩,p,hp,B,hB,hl,hr⟩ := hf x hx
    have h₁ := (Nat.le_of_dvd (posD hs.1) (dvdD hp)).trans (ha.trans hu)
    have h₂ := (Nat.le_of_dvd (posD hs.2.1) ⟨_,split_prod hB⟩).trans (hb.trans hu)
    obtain ⟨i,hi,e,f'⟩ := dyadic_scale (hs.1 p hp).pos h₁
    obtain ⟨j,hj,g,h⟩ := dyadic_scale (posD (hs.2.1.sub hB)) h₂
    exact ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,mem_filter.mpr
      ⟨hx,hl.trans h.le,(Nat.mul_le_mul_right T g).trans (hr.trans f'.le),p,hp,e,f',B,hB,g,h⟩⟩
  · rintro ⟨i,j⟩ _
    rcases (f (i,j)).eq_empty_or_nonempty with he | ⟨x,hx⟩
    · simp [he]
    obtain ⟨_,h₁,h₂,_⟩ := mem_filter.mp hx
    apply le_trans _ (bridge_arith (by omega : 0 < T) (Nat.two_pow_pos i) (Nat.two_pow_pos j) h₁ h₂)
    apply aff_large_pre (k:=k) (J:=J) (Nat.two_pow_pos i) (Nat.two_pow_pos j)
    exact fun y hy => ⟨(hf y (mem_filter.mp hy).1).1,(mem_filter.mp hy).2.2.2⟩

#print axioms aff_large
end E307.PS.Gate

