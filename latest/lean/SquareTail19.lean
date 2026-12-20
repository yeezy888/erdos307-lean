import Weights19

/-!
Finite selection and exponent comparisons for the large-square tail.
No prime distribution theorem or asymptotic bound is imported as an axiom.
Numerals 11/10 and 51/50 are base-D logarithmic weights.
-/
open Finset E307.Dec19
noncomputable section
namespace E307.SquareTail19
variable {A U : Bag} {w : Weight} {h : ℝ}

def Reach (w : Weight) (h : ℝ) (U : Bag) : Prop :=
  h ≤ wt w U ∧ ∀ p ∈ U, wt w U < h + w p

lemma reach (hh : h ≤ wt w A) : ∃ U ⊆ A, Reach w h U := by
  let S := A.powerset.filter (fun U => h ≤ wt w U)
  have hn : S.Nonempty := ⟨A,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hh⟩⟩
  obtain ⟨U,hu,hm⟩ := exists_min_image S Finset.card hn
  obtain ⟨hu',hh'⟩ := mem_filter.mp hu
  refine ⟨U,mem_powerset.mp hu',hh',?_⟩
  intro p hp
  by_contra! hbad
  have hs : U.erase p ∈ S := by
    exact mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset p U).trans (mem_powerset.mp hu')),
      by linarith [wt_erase w hp]⟩
  exact (not_lt_of_ge (hm (U.erase p) hs)) (card_erase_lt_of_mem hp)

lemma two_of_reach (hh : 0 < h) (hu : Reach w h U)
    (hb : ∀ p ∈ U, w p < h) : ∃ p ∈ U, ∃ q ∈ U, p ≠ q := by
  have hn : U.Nonempty := by
    by_contra he
    have he' := hu.1
    rw [not_nonempty_iff_eq_empty.mp he,wt_empty] at he'
    linarith
  obtain ⟨p,hp⟩ := hn
  refine ⟨p,hp,?_⟩
  by_contra! hd
  have he : U = {p} := by
    ext q
    exact ⟨fun hq => mem_singleton.mpr (hd q hq).symm, fun hq => (mem_singleton.mp hq).symm ▸ hp⟩
  have he' := hu.1
  rw [he,wt_single] at he'
  exact (not_lt_of_ge he') (hb p hp)

def Good (w : Weight) (U : Bag) : Prop :=
  ∃ m : ℝ, (∀ p ∈ U, m ≤ w p) ∧ m ≤ 11/20 ∧ 11/10 ≤ wt w U ∧
    wt w U ≤ 11/10 + m ∧ wt w U ≤ 33/20 ∧
    wt w U + 1 ≤ 2 * wt w U - 1/10 ∧
    3 * wt w U - 3/2 - 3*m/4 ≤ 2 * wt w U - 1/10

lemma one_block (hA : 11/10 ≤ wt w A)
    (hp : ∀ p ∈ A, w p ≤ 51/50)
    (hq : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → w p + w q ≤ 11/10) :
    ∃ U ⊆ A, Good w U := by
  obtain ⟨U,hs,hu⟩ := reach hA
  obtain ⟨p,hp',q,hq',hne⟩ := two_of_reach (by norm_num : (0:ℝ)<11/10)
    hu (fun i hi => by linarith [hp i (hs hi)])
  obtain ⟨r,hr,hm⟩ := exists_min_image U w ⟨p,hp'⟩
  have h1 := hu.1
  have h2 := hu.2 r hr
  have h3 : w r ≤ 11/20 := by
    linarith [hm p hp',hm q hq',hq p (hs hp') q (hs hq') hne]
  exact ⟨U,hs,w r,hm,h3,h1,h2.le,by linarith,by linarith,by linarith⟩

theorem tail_cases (hA : 50/17 ≤ wt w A) :
    (∃ p ∈ A, 51/50 < w p) ∨
    (∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ 11/10 < w p + w q ∧ 2/25 < w p ∧ 2/25 < w q) ∨
    (∃ U ⊆ A, ∃ V ⊆ A \ U, Good w U ∧ Good w V) := by
  by_cases hp : ∃ p ∈ A, 51/50 < w p
  · exact Or.inl hp
  push Not at hp
  right
  by_cases hq : ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ 11/10 < w p + w q
  · obtain ⟨p,hp',q,hq',hne,hs⟩ := hq
    exact Or.inl ⟨p,hp',q,hq',hne,hs,by linarith [hp q hq'],by linarith [hp p hp']⟩
  push Not at hq
  obtain ⟨U,hu,gu⟩ := one_block (by linarith : 11/10 ≤ wt w A) hp hq
  have h1 : wt w U ≤ 33/20 := by
    obtain ⟨_,_,_,_,_,h1,_⟩ := gu
    exact h1
  have h2 : 11/10 ≤ wt w (A \ U) := by linarith [wt_sub (w := w) hu]
  obtain ⟨V,hv,gv⟩ := one_block h2 (fun p h => hp p (mem_sdiff.mp h).1)
    (fun p h q i => hq p (mem_sdiff.mp h).1 q (mem_sdiff.mp i).1)
  exact Or.inr ⟨U,hu,V,hv,gu,gv⟩


/-- If a collection has weight at least h, either one atom suffices or a
minimal collection has weight less than 2h. Applies also to the small-ball estimate. -/
theorem window {b : ℝ} (hh : 0 < h) (hb : 2*h ≤ b) (ha : h ≤ wt w A)
    (hp : ∀ p ∈ A, w p ≤ b) :
    ∃ U ⊆ A, h ≤ wt w U ∧ wt w U ≤ b := by
  by_cases hx : ∃ p ∈ A, h ≤ w p
  · obtain ⟨p,hp',hx⟩ := hx
    refine ⟨{p},singleton_subset_iff.mpr hp',?_⟩
    rw [wt_single]
    exact ⟨hx,hp p hp'⟩
  push Not at hx
  obtain ⟨U,hs,hu⟩ := reach ha
  obtain ⟨p,hp',_⟩ := two_of_reach hh hu (fun p h => hx p (hs h))
  exact ⟨U,hs,hu.1,by linarith [hu.2 p hp',hx p (hs hp')]⟩

theorem large_split (ha : wt w A = 1) (hp : ∀ p ∈ A, w p ≤ 2/3) :
    ∃ U ⊆ A, 1/3 ≤ wt w U ∧ 1/3 ≤ wt w (A \ U) := by
  obtain ⟨U,hs,h1,h2⟩ := window (by norm_num : (0:ℝ)<1/3) (by norm_num)
    (by linarith : 1/3 ≤ wt w A) hp
  exact ⟨U,hs,h1,by linarith [wt_sub (w := w) hs]⟩

theorem square_sieve_exponents {u v m : ℝ} (hu : 1/3 ≤ u) (hv : 1/3 ≤ v)
    (hm : m ≤ 32/100) :
    m - 33/100 ≤ -1/150 ∧
    m/2 + 33/100 - 1/2 ≤ -1/150 ∧
    (m-u)/2 ≤ -1/150 ∧ (m-v)/2 ≤ -1/150 := by
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

#print axioms tail_cases
#print axioms window
#print axioms large_split
#print axioms square_sieve_exponents
end E307.SquareTail19

