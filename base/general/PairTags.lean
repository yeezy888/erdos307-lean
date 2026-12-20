import UnionCover

open Finset
namespace E307.Shift
variable {A B S T : Bag} {a b d p n m K J u c : ℕ} {w : ℕ → ℕ}
variable {z : ℤ} {X L H : ℕ}

variable {F : Finset (Bag × Bag)} {x y : Bag × Bag} {r s V : ℕ}


/-- Congruences of one product imply the same congruences for the other.
    Holds for every family on a fixed sum or a fixed signed difference. -/
def Parallel (x y : Bag × Bag) :=
  ∀ k : ℕ, D x.1 ≡ D y.1 [MOD k] ↔ D x.2 ≡ D y.2 [MOD k]

theorem parallel_sum (he : D x.1 + D x.2 = D y.1 + D y.2) : Parallel x y := by
  intro k
  have h : D x.1 + D x.2 ≡ D y.1 + D y.2 [MOD k] := congrArg (fun t => t%k) he
  exact ⟨fun hh => Nat.ModEq.add_left_cancel hh h, fun hh => Nat.ModEq.add_right_cancel hh h⟩

theorem parallel_gap (he : (D x.2:ℤ) - D x.1 = (D y.2:ℤ) - D y.1) : Parallel x y := by
  intro k
  have h : D x.1 + D y.2 ≡ D y.1 + D x.2 [MOD k] :=
    congrArg (fun t => t%k) (by omega : D x.1 + D y.2 = D y.1 + D x.2)
  exact ⟨fun hh => (Nat.ModEq.add_left_cancel hh h).symm,
    fun hh => Nat.ModEq.add_right_cancel hh.symm h⟩

theorem congr_one {P Q : Bag} (hp : Primes P) (_hq : Primes Q) (ht : T ⊆ P) (hs : T ⊆ Q)
    (he : N P ≡ N Q [MOD D T]) : D P ≡ D Q [MOD (D T)^2] := by
  have eq (A : Bag) : W (fun _ => 1) A = N A := by simp [W,N]
  have hm {A : Bag} (h : T ⊆ A) : N A ≡ N T * D (A \ T) [MOD D T] := by
    rw [← eq A, w_split _ h, eq T,add_comm]
    exact Nat.ModEq.modulus_mul_add
  have hc := Nat.ModEq.cancel_left_of_coprime (reduced (hp.sub ht))
    ((hm ht).symm.trans (he.trans (hm hs)))
  rw [d_sdiff ht,d_sdiff hs,sq]
  exact hc.mul_left' _

theorem same_first (hx : Sol x) (hy : Sol y) (hp : Parallel x y)
    (h₁ : T ⊆ x.1) (h₂ : T ⊆ y.1) : D x.1 ≡ D y.1 [MOD (D T)^2] := by
  have h : D x.1 ≡ D y.1 [MOD D T] := by
    rw [d_sdiff h₁,d_sdiff h₂]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  apply congr_one hx.1 hy.1 h₁ h₂
  rw [← exchange hx.1 hx.2.1 hx.2.2,←exchange hy.1 hy.2.1 hy.2.2]
  exact (hp _).mp h

theorem flipSol (hx : Sol x) : Sol x.swap :=
  ⟨hx.2.1,hx.1,by change mass x.2 * mass x.1 = 1; rw [mul_comm,hx.2.2]⟩

theorem same_both (hx : Sol x) (hy : Sol y) (hp : Parallel x y)
    (h₁ : A ⊆ x.1) (h₂ : A ⊆ y.1) (h₃ : B ⊆ x.2) (h₄ : B ⊆ y.2) :
    D x.1 ≡ D y.1 [MOD (D A * D B)^2] := by
  have hc : Nat.Coprime (D A) (D B) := by
    have hd := separated hx.1 hx.2.1 hx.2.2
    apply Nat.coprime_prod_left_iff.mpr
    intro a ha
    apply Nat.coprime_prod_right_iff.mpr
    intro b hb
    apply (Nat.coprime_primes (hx.1 a (h₁ ha)) (hx.2.1 b (h₃ hb))).mpr
    rintro rfl
    exact disjoint_left.mp hd (h₁ ha) (h₃ hb)
  rw [mul_pow,← Nat.modEq_and_modEq_iff_modEq_mul ((hc.pow_left 2).pow_right 2)]
  exact ⟨same_first hx hy hp h₁ h₂,(hp _).mpr
    (same_first (flipSol hx) (flipSol hy) (fun k => (hp k).symm) h₃ h₄)⟩

def PairTag (u r s : ℕ) (x : Bag × Bag) :=
  (∃ A ⊆ x.1, D A = r) ∧ (∃ B ⊆ x.2, D B = s) ∧ (r*s ≤ u → D x.1 = r)

theorem tag_pair (hx : Sol x) (hc : x.1.card * x.2.card ≤ H) (hh : 0 < H) (u : ℕ) :
    ∃ r s, 0 < r ∧ 0 < s ∧ r*s ≤ H*(u+1) ∧ PairTag u r s x := by
  obtain ⟨ha,hb,he⟩ := hx
  by_cases h : D (x.1 ∪ x.2) ≤ u
  · rw [show D (x.1 ∪ x.2) = D x.1 * D x.2 from prod_union (separated ha hb he)] at h
    exact ⟨D x.1,D x.2,posD ha,posD hb,
      h.trans (le_trans (by omega : u ≤ u+1) (Nat.le_mul_of_pos_left _ hh)),
      ⟨_,Subset.rfl,rfl⟩,⟨_,Subset.rfl,rfl⟩,fun _ => rfl⟩
  by_cases hu : u = 0
  · exact ⟨1,1,by decide,by decide,by rw [hu];simp;omega,
      ⟨∅,empty_subset _,by simp [D]⟩,⟨∅,empty_subset _,by simp [D]⟩,by omega⟩
  obtain ⟨T,ht,hl,hr⟩ := flex_union ha hb he hc (u+1) 1 (by decide) (by omega)
    (by rw [one_mul];omega)
  rw [one_mul,split_d (separated ha hb he) ht] at hl hr
  exact ⟨_,_,posD (ha.sub inter_subset_right),posD (hb.sub inter_subset_right),hr,
    ⟨_,inter_subset_right,rfl⟩,⟨_,inter_subset_right,rfl⟩,by omega⟩

theorem pair_space (hx : Sol x) (hy : Sol y) (hp : Parallel x y)
    (ht : PairTag u r s x) (hs : PairTag u r s y) : D x.1 ≡ D y.1 [MOD (r*s)^2] := by
  obtain ⟨⟨A,ha,ea⟩,⟨B,hb,eb⟩,_⟩ := ht
  obtain ⟨⟨A',ha',ea'⟩,⟨B',hb',eb'⟩,_⟩ := hs
  have h₁ := recover_set (hx.1.sub ha) (hy.1.sub ha') (ea.trans ea'.symm)
  have h₂ := recover_set (hx.2.1.sub hb) (hy.2.1.sub hb') (eb.trans eb'.symm)
  subst A'; subst B'
  rw [← ea,← eb]
  exact same_both hx hy hp ha ha' hb hb'

#print axioms pair_space
#print axioms tag_pair
end E307.Shift

