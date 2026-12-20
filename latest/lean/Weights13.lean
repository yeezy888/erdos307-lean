import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Tail argument at total weight 13. Adapted from Weights19. -/
open Finset
noncomputable section
namespace E307.Tail13
abbrev Bag := Finset ℕ
abbrev Weight := ℕ → ℝ
def wt (w : Weight) (A : Bag) : ℝ := ∑ i ∈ A, w i
def before (A : Bag) (i : ℕ) : Bag := A.filter (· < i)
def jump (w : Weight) (A : Bag) (i : ℕ) := w i - wt w (before A i)

variable {A B C U V : Bag} {w : Weight} {e g h d z : ℝ} {p q : ℕ}

structure Side (w : Weight) (A : Bag) (e : ℝ) : Prop where
  total : wt w A = 13
  pos : ∀ i ∈ A, 0 < w i
  inc : ∀ i ∈ A, ∀ j ∈ A, i < j → w i < w j
  bound : ∀ i ∈ A, w i ≤ 4 + e
  exc : ∃ j : ℕ, ∀ i ∈ A, i ≠ j → w i ≤ 2 + e

def Link (w : Weight) (A B : Bag) (e : ℝ) : Prop :=
  ∀ p ∈ A, jump w A p ≤ wt w (before B p) + e

structure Mesh (w : Weight) (A : Bag) (g : ℝ) : Prop where
  upper : ∀ p ∈ A, jump w A p ≤ g
  witness : ∃ p ∈ A, jump w A p = g

@[simp] lemma wt_empty (w : Weight) : wt w ∅ = 0 := by simp [wt]
@[simp] lemma wt_single (w : Weight) (p : ℕ) : wt w {p} = w p := by simp [wt]
lemma wt_insert (w : Weight) (hp : p ∉ A) :
    wt w (insert p A) = w p + wt w A := sum_insert hp
lemma wt_sub (w : Weight) (h : U ⊆ A) :
    wt w (A \ U) + wt w U = wt w A := sum_sdiff h
lemma wt_erase (w : Weight) (hp : p ∈ A) :
    wt w (A.erase p) + w p = wt w A := sum_erase_add _ _ hp
lemma wt_mono (hA : Side w A e) (hu : U ⊆ V) (hv : V ⊆ A) : wt w U ≤ wt w V :=
  sum_le_sum_of_subset_of_nonneg hu fun i hi _ => (hA.pos i (hv hi)).le

lemma wt_nonneg (hA : Side w A e) (hu : U ⊆ A) : 0 ≤ wt w U :=
  sum_nonneg fun i hi => (hA.pos i (hu hi)).le

lemma Side.ne (hA : Side w A e) : A.Nonempty := by
  by_contra hh
  have ht := hA.total
  rw [not_nonempty_iff_eq_empty.mp hh, wt_empty] at ht
  norm_num at ht

lemma before0 (A : Bag) (p : ℕ) : before A p ⊆ A := filter_subset _ _
lemma before_le (hA : Side w A e) (hp : p ≤ q) :
    wt w (before A p) ≤ wt w (before A q) := by
  apply wt_mono hA _ (before0 A q)
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1,lt_of_lt_of_le (mem_filter.mp hi).2 hp⟩

lemma Side.mesh (hA : Side w A e) : ∃ g, Mesh w A g := by
  obtain ⟨p,hp,hq⟩ := exists_max_image A (jump w A) hA.ne
  exact ⟨_,hq,p,hp,rfl⟩

lemma Mesh.positive (hg : Mesh w A g) (hA : Side w A e) : 0 < g := by
  obtain ⟨p,hp,hq⟩ := exists_min_image A id hA.ne
  have h0 : before A p = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    exact (not_lt.mpr (hq i (mem_filter.mp hi).1)) (mem_filter.mp hi).2
  have hh := hg.upper p hp
  simp [jump,h0] at hh
  exact (hA.pos p hp).trans_le hh

lemma Mesh.small (hg : Mesh w A g) (hA : Side w A e) (he : e ≤ 1/100)
    (hp : p ∈ A) (hh : jump w A p = g) : w p ≤ 2+e := by
  obtain ⟨j,hj⟩ := hA.exc
  by_contra! h
  have hpj : p = j := by by_contra hn; exact h.not_ge (hj p hp hn)
  have ha : A.erase p ⊆ before A p := by
    intro i hi
    obtain ⟨hne,hi'⟩ := mem_erase.mp hi
    have hiw := hj i hi' (hne.trans_eq hpj)
    refine mem_filter.mpr ⟨hi',?_⟩
    by_contra! hc
    linarith [hA.inc p hp i hi' (lt_of_le_of_ne hc (Ne.symm hne))]
  have hl := wt_mono hA ha (before0 A p)
  unfold jump at hh
  linarith [wt_erase w hp,hA.total,hg.positive hA,hA.bound p hp]

theorem mesh_sum (hA : Side w A e) (hB : Side w B e) (he : e ≤ 1/100)
    (hAB : Link w A B e) (hBA : Link w B A e) (ha : Mesh w A h) (hb : Mesh w B g) :
    h+g ≤ 2+2*e := by
  obtain ⟨p,hp,hp'⟩ := ha.witness
  obtain ⟨q,hq,hq'⟩ := hb.witness
  rcases le_total p q with hl|hl
  · have hq0 := hb.small hB he hq hq'
    have h1 := hAB p hp
    rw [hp'] at h1
    unfold jump at hq'
    linarith [before_le hB hl]
  · have hp0 := ha.small hA he hp hp'
    have h1 := hBA q hq
    rw [hq'] at h1
    unfold jump at hp'
    linarith [before_le hA hl]


lemma cover_aux (A : Bag) (w : Weight) (hg : 0 ≤ g)
    (gap : ∀ i ∈ A, jump w A i ≤ g)
    (z : ℝ) (hz : 0 ≤ z) (ht : z ≤ wt w A) :
    ∃ D ⊆ A, z ≤ wt w D ∧ wt w D ≤ z+g := by
  induction A using induction_on_max generalizing z with
  | empty =>
    rw [wt_empty] at ht
    exact ⟨∅,Subset.rfl,by rw [wt_empty]; exact ht,by rw [wt_empty]; linarith⟩
  | insert a s hs ih =>
    have ha : a ∉ s := fun h => (lt_irrefl a) (hs a h)
    have hpre : before (insert a s) a = s := by
      ext i
      simp only [before,mem_filter,mem_insert]
      constructor
      · rintro ⟨h|h,hlt⟩
        · exact ((ne_of_lt hlt) h).elim
        · exact h
      · exact fun hi => ⟨Or.inr hi,hs i hi⟩
    have next : ∀ i ∈ s, jump w s i ≤ g := by
      intro i hi
      have he : before (insert a s) i = before s i := by
        ext x
        simp only [before,mem_filter,mem_insert]
        constructor
        · rintro ⟨h|h,hlt⟩
          · subst x; exact ((not_lt_of_ge (hs i hi).le) hlt).elim
          · exact ⟨h,hlt⟩
        · exact fun h => ⟨Or.inr h.1,h.2⟩
      have q := gap i (mem_insert_of_mem hi)
      unfold jump at *
      rwa [he] at q
    by_cases hh : z ≤ wt w s
    · obtain ⟨D,hD,h1,h2⟩ := ih next z hz hh
      exact ⟨D,hD.trans (subset_insert _ _),h1,h2⟩
    rw [wt_insert w ha] at ht
    by_cases hx : z ≤ w a
    · have h := gap a (mem_insert_self _ _)
      unfold jump at h
      rw [hpre] at h
      exact ⟨{a},singleton_subset_iff.mpr (mem_insert_self _ _),by rwa [wt_single],
        by rw [wt_single];linarith⟩
    obtain ⟨D,hD,h1,h2⟩ := ih next (z-w a) (by linarith) (by linarith)
    have h3 := wt_insert w (show a ∉ D from fun hh => ha (hD hh))
    exact ⟨insert a D, insert_subset_insert a hD,by linarith,by linarith⟩

lemma Mesh.cover (hg : Mesh w A g) (hA : Side w A e) (z : ℝ)
    (h1 : 0 ≤ z) (h2 : z ≤ 13) : ∃ D ⊆ A, z ≤ wt w D ∧ wt w D ≤ z+g :=
  cover_aux A w (hg.positive hA).le hg.upper z h1 (by rwa [hA.total])

structure Partition (w : Weight) (A U V : Bag) (d : ℝ) : Prop where
  small : U ⊆ A
  large : V = A \ U
  left : wt w U + wt w V = wt w A
  right : wt w V - wt w U = d
  nonneg : 0 ≤ d
  optimal : ∀ D ⊆ A, wt w D ≤ wt w U ∨ wt w V ≤ wt w D

lemma partition (hA : Side w A e) (hc : C ⊆ A) : ∃ U V d, Partition w C U V d := by
  let F := C.powerset.filter fun D => wt w D ≤ wt w C/2
  have hne : F.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset C),?_⟩⟩
    rw [wt_empty]
    linarith [wt_nonneg hA hc]
  obtain ⟨U,hU,hmax⟩ := exists_max_image F (wt w) hne
  have hu := mem_powerset.mp (mem_filter.mp hU).1
  have hul := (mem_filter.mp hU).2
  let V := C \ U
  have hv : wt w V + wt w U = wt w C := wt_sub w hu
  have ho : ∀ D ⊆ C, wt w D ≤ wt w U ∨ wt w V ≤ wt w D := by
    intro D hd
    by_cases h8 : wt w D ≤ wt w C/2
    · exact Or.inl (hmax D (mem_filter.mpr ⟨mem_powerset.mpr hd,h8⟩))
    have hs := wt_sub w hd
    have hl := hmax (C \ D) (mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,by linarith⟩)
    exact Or.inr (by linarith)
  exact ⟨U,V,wt w V - wt w U,hu,rfl,by linarith,rfl,by linarith,ho⟩

lemma Partition.sub (hp : Partition w A U V d) : V ⊆ A := by
  rw [hp.large];exact sdiff_subset
lemma Partition.dis (hp : Partition w A U V d) : Disjoint U V := by
  rw [hp.large]
  exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi

lemma Partition.minimal (hp : Partition w A U V d) (hA : Side w B e) (hc : A ⊆ B)
    (h : p ∈ V) : d ≤ w p := by
  have hni : p ∉ U := fun hi => disjoint_left.mp hp.dis hi h
  have h1 := hp.optimal (insert p U) (insert_subset (hp.sub h) hp.small)
  rw [wt_insert w hni] at h1
  rcases h1 with h1|h1 <;> linarith [hp.left,hp.right,hA.pos p (hc (hp.sub h))]

lemma Partition.swap (hp : Partition w A U V d) (h : p ∈ V)
    (hs : C ⊆ U) (hc : wt w C < w p) : wt w C ≤ w p - d := by
  have hn : p ∉ U := fun hi => disjoint_left.mp hp.dis hi h
  have hx : p ∉ U \ C := fun h => hn (mem_sdiff.mp h).1
  have h1 := hp.optimal (insert p (U \ C))
    (insert_subset (hp.sub h) (sdiff_subset.trans hp.small))
  rw [wt_insert w hx] at h1
  rcases h1 with h1|h1 <;> linarith [wt_sub w hs,hp.left,hp.right]

lemma Side.two (hB : Side w B e) (he : e ≤ 1/100) (h : V ⊆ B) (h5 : 5 ≤ wt w V)
    (hq : q ∈ V) (hmin : ∀ i ∈ V, q ≤ i) : w q ≤ 2 + e := by
  obtain ⟨j,hj⟩ := hB.exc
  by_contra! hn
  have hx : V.erase q = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    have hji : q = j := by by_contra hne; exact hn.not_ge (hj q (h hq) hne)
    have hm := hB.inc q (h hq) i (h hi) (lt_of_le_of_ne (hmin i hi) hne.symm)
    linarith [hj i (h hi) (hne.trans_eq hji)]
  have h0 := wt_erase w hq
  rw [hx,wt_empty] at h0
  linarith [hB.bound q (h hq)]

lemma three_late (hB : Side w B e) (he : e ≤ 1/100)
    (hm : wt w (before B q) ≤ 2 + e) (hq : q ∈ B) :
    ∃ D ⊆ B \ before B q, 3 * w q ≤ wt w D ∧ wt w D ≤ 6+3*e := by
  obtain ⟨j,hj⟩ := hB.exc
  let S := B \ before B q
  have ht : wt w S + wt w (before B q) = 13 :=
    (wt_sub w (before0 B q)).trans hB.total
  let F := S.erase j
  have fs : F ⊆ S := erase_subset _ _
  have sb : S ⊆ B := sdiff_subset
  have fb : F ⊆ B := fs.trans sb
  have hL : 6 ≤ wt w F := by
    by_cases hx : j ∈ S
    · have hz : wt w F + w j = wt w S := wt_erase w hx
      linarith [hB.bound j (sb hx)]
    · have hz : F = S := erase_eq_of_notMem hx
      rw [hz];linarith
  have maxw : ∀ i ∈ F, w i ≤ 2 + e := fun i hi => hj i (fb hi) (mem_erase.mp hi).1
  have h3 : 3 ≤ F.card := by
    have hu := sum_le_card_nsmul F w (2+e) maxw
    rw [nsmul_eq_mul] at hu
    change wt w F ≤ _ at hu
    by_contra! h
    have h2 : (F.card : ℝ) ≤ 2 := by exact_mod_cast (by omega : F.card ≤ 2)
    have h4 := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) F.card)
    linarith
  obtain ⟨D,hD,hd⟩ := exists_subset_card_eq h3
  have hl : ∑ _ ∈ D, w q ≤ wt w D := by
    apply sum_le_sum
    intro i hi
    have hb := fb (hD hi)
    have hn := (mem_sdiff.mp (fs (hD hi))).2
    rcases lt_trichotomy i q with hh|rfl|hh
    · exact (hn (mem_filter.mpr ⟨hb,hh⟩)).elim
    · exact le_rfl
    · exact (hB.inc q hq i hb hh).le
  rw [sum_const,nsmul_eq_mul,hd] at hl
  have hu := sum_le_card_nsmul D w (2+e) (fun i hi => maxw i (hD hi))
  rw [nsmul_eq_mul,hd] at hu
  norm_num at hu hl
  exact ⟨D,hD.trans fs,hl,by unfold wt;linarith⟩

end E307.Tail13

