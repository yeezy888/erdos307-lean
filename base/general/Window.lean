import Weighted

open Finset
namespace E307.Shift
variable {A B S T : Bag} {a b d p n m K J u c : ℕ} {w : ℕ → ℕ}
variable {z : ℤ} {X L H : ℕ}


/-!
A one-window version of the dense-divisor argument.  It is enough that
the uncovered part, if there is one, have product bounded by twice the shift.
-/

def Flex (A : Bag) (u H : ℕ) :=
  ∀ t : ℕ, 0 < t → t < u → u ≤ t*D A →
    ∃ T ⊆ A, u ≤ t*D T ∧ t*D T ≤ H*u

theorem flex_empty : Flex ∅ u H := by
  intro t _ hlu he
  simp [D] at he
  omega

theorem Flex.extend (hf : Flex A u H) (hp : p ∉ A) (hb : p ≤ H*D A)
    (hp0 : 0 < p) :
    Flex (insert p A) u H := by
  intro t ht htu he
  by_cases h₁ : u ≤ t*D A
  · obtain ⟨T,hT,hx⟩ := hf t ht htu h₁
    exact ⟨T, hT.trans (subset_insert _ _), hx⟩
  have hd : D (insert p A) = p*D A := Finset.prod_insert hp
  rw [hd,←mul_assoc] at he
  by_cases h₂ : u ≤ t*p
  · refine ⟨{p}, singleton_subset_iff.mpr (mem_insert_self p A), ?_⟩
    simp only [D,prod_singleton]
    refine ⟨h₂,?_⟩
    calc
      _ ≤ t * (H*D A) := Nat.mul_le_mul_left t hb
      _ = H * (t*D A) := by ring
      _ ≤ _ := Nat.mul_le_mul_left H (by omega)
  obtain ⟨T,hT,hl,hr⟩ := hf (t*p) (by positivity) (by omega) he
  refine ⟨insert p T, insert_subset_insert p hT, ?_⟩
  rw [show D (insert p T) = p*D T from prod_insert (fun h => hp (hT h)),← mul_assoc]
  exact ⟨hl,hr⟩

theorem get_flex (hs : Primes S) (u H : ℕ) :
    ∃ A ⊆ S, Flex A u H ∧ ∀ p ∈ S \ A, H * D A < p := by
  classical
  let F := S.powerset.filter (fun A => Flex A u H)
  have hn : F.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),flex_empty⟩⟩
  obtain ⟨A,hA,hmax⟩ := exists_max_image F Finset.card hn
  obtain ⟨has,ha⟩ := mem_filter.mp hA
  have hs' := mem_powerset.mp has
  refine ⟨A,hs',ha,?_⟩
  intro p hp
  obtain ⟨hps,hpa⟩ := mem_sdiff.mp hp
  by_contra! he
  have hfl := ha.extend hpa he (hs p hps).pos
  have hm := hmax (insert p A) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hps hs'),hfl⟩)
  rw [card_insert_of_notMem hpa] at hm
  omega

theorem small_mass (hJ : 0 < J) (hs : (∑ p ∈ B, w p) ≤ J)
    (h : ∀ p ∈ B, 2*J*a < p) :
    2*a*W w B ≤ D B := by
  apply Nat.le_of_mul_le_mul_left _ hJ
  rw [← mul_assoc]
  unfold W
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ p ∈ B, w p * D B := by
      refine sum_le_sum fun p hp => ?_
      calc
        _ = w p * ((2*J*a)*D (B.erase p)) := by ring
        _ ≤ w p * (p * D (B.erase p)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (h p hp).le)
        _ = _ := by rw [mul_comm p, splitD hp]
    _ ≤ _ := by rw [←Finset.sum_mul]; exact Nat.mul_le_mul_right _ hs

theorem remainder_bound (hg : Good w S) (ha : A ⊆ S)
    (hh : 2 * D A * W w (S \ A) ≤ D (S \ A))
    (hb : W w S ≤ D S+c) (hl : D S ≤ W w S+c) :
    D (S \ A) ≤ 2*c := by
  have hx := (hg.sub ha).neq
  rw [w_split _ ha, d_sdiff ha] at hb hl
  rcases lt_or_gt_of_ne hx with h | h
  · have hx' := Nat.mul_le_mul_right (D (S \ A)) (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at hx'
    rw [mul_assoc] at hh
    omega
  · have hx' := Nat.mul_le_mul_right (D (S \ A)) (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at hx'
    omega

/-- A divisor within a controlled interval. No bound on the number of
    distinct bases is assumed. The conclusion retains the subset explicitly. -/
theorem window (hg : Good w S) (hJ : 0 < J) (hs : (∑ p ∈ S, w p) ≤ J)
    (hb : W w S ≤ D S+c) (hl : D S ≤ W w S+c) (hu : u ≤ D S) :
    ∃ T ⊆ S, u ≤ D T ∧ D T ≤ max (2*J*u) (2*c) := by
  obtain ⟨A,ha,hf,hm⟩ := get_flex hg.1 u (2*J)
  have hs' : (∑ p ∈ S \ A, w p) ≤ J :=
    le_trans (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)) hs
  have hc := remainder_bound hg ha (small_mass hJ hs' hm) hb hl
  by_cases h₁ : u ≤ D (S \ A)
  · exact ⟨S \ A, sdiff_subset, h₁, le_max_of_le_right hc⟩
  rw [d_sdiff ha, mul_comm] at hu
  obtain ⟨T,ht,h₁',h₂'⟩ := hf _ (posD (hg.1.sub sdiff_subset)) (by omega) hu
  have hd : Disjoint (S \ A) T := disjoint_sdiff.symm.mono_right ht
  refine ⟨(S \ A) ∪ T,union_subset sdiff_subset (ht.trans ha),?_⟩
  rw [show D ((S \ A) ∪ T) = D (S \ A)*D T from prod_union hd]
  exact ⟨h₁',le_max_of_le_left h₂'⟩

#print axioms window
end E307.Shift

