import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite partitions and reciprocal-sieve rows at total weight 9.
    An adaptation of Weights13 and Select13 with a smaller exceptional cap. -/
open Finset
noncomputable section
namespace E307.Tail9
abbrev Bag := Finset ℕ
abbrev Weight := ℕ → ℝ
def wt (w : Weight) (A : Bag) : ℝ := ∑ i ∈ A, w i
def before (A : Bag) (i : ℕ) : Bag := A.filter (· < i)
def jump (w : Weight) (A : Bag) (i : ℕ) := w i - wt w (before A i)

variable {A B C U V : Bag} {w : Weight} {e g h d z : ℝ} {p q : ℕ}

structure Side (w : Weight) (A : Bag) (e : ℝ) : Prop where
  total : wt w A = 9
  pos : ∀ i ∈ A, 0 < w i
  inc : ∀ i ∈ A, ∀ j ∈ A, i < j → w i < w j
  bound : ∀ i ∈ A, w i ≤ 3 + e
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
    (h1 : 0 ≤ z) (h2 : z ≤ 9) : ∃ D ⊆ A, z ≤ wt w D ∧ wt w D ≤ z+g :=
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

lemma Side.two (hB : Side w B e) (he : e ≤ 1/100) (h : V ⊆ B) (h5 : 3 + 2/100 ≤ wt w V)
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

def floorOn (w : Weight) (U : Bag) (m : ℝ) : Prop :=
  0 ≤ m ∧ ∀ i ∈ U, m ≤ w i

variable {m n : ℝ}
lemma floorOn.sub (hu : floorOn w U m) (hs : V ⊆ U) : floorOn w V m :=
  ⟨hu.1,fun i hi => hu.2 i (hs hi)⟩

lemma tailFloor (hA : Side w A e) (hp : p ∈ A) :
    floorOn w (A \ before A p) (w p) := by
  refine ⟨(hA.pos p hp).le,?_⟩
  intro i hi
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
  rcases lt_trichotomy i p with hl|rfl|hl
  · exact (h2 (mem_filter.mpr ⟨h1,hl⟩)).elim
  · exact le_rfl
  · exact (hA.inc p hp i h1 hl).le

lemma part_min (hA : Side w A e) (he1 : e ≤ 1/100) (hp : p ∈ A)
    (ht : T = A \ before A p) (hs : 63/10 ≤ wt w T)
    (pa : Partition w T U V d) :
    ∃ i ∈ V, floorOn w V (w i) ∧ w p ≤ w i ∧ w i ≤ 2+e ∧
      d ≤ w i ∧ (w i = w p ∨ w p + d ≤ w i) := by
  have hta : T ⊆ A := ht.symm ▸ (sdiff_subset : A \ before A p ⊆ A)
  have hv := pa.sub.trans hta
  have hv5 : 3 + 2/100 ≤ wt w V := by linarith [pa.left,pa.right,pa.nonneg]
  have hn : V.Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh,wt_empty] at hv5
    norm_num at hv5
  obtain ⟨i,hi,hmin⟩ := exists_min_image V id hn
  have low : floorOn w V (w i) := by
    refine ⟨(hA.pos i (hv hi)).le,?_⟩
    intro j hj
    rcases lt_or_eq_of_le (hmin j hj : i ≤ j) with hj'|rfl
    · exact (hA.inc i (hv hi) j (hv hj) hj').le
    · exact le_rfl
  have htmin := tailFloor hA hp
  rw [← ht] at htmin
  have hl := htmin.2 i (pa.sub hi)
  refine ⟨i,hi,low,hl,hA.two he1 hv hv5 hi hmin,pa.minimal hA hta hi,?_⟩
  rcases eq_or_lt_of_le hl with heq|hlt
  · exact Or.inl heq.symm
  have hpT : p ∈ T := by rw [ht];simp [before,hp]
  have hpu : p ∈ U := by
    by_contra hn
    have hpv : p ∈ V := pa.large.symm ▸ (mem_sdiff.mpr ⟨hpT,hn⟩ : p ∈ T \ U)
    exact hlt.not_ge (low.2 _ hpv)
  have h := pa.swap hi (singleton_subset_iff.mpr hpu) (by rwa [wt_single])
  rw [wt_single] at h
  exact Or.inr (by linarith)


lemma Partition.mesh_bound (hp : Partition w A U V d) (hg : 0 ≤ g)
    (hg' : ∀ i ∈ A, jump w A i ≤ g) (h0 : 0 ≤ wt w U) : d ≤ g := by
  by_contra! h
  obtain ⟨D,hD,h1,h2⟩ := cover_aux A w hg hg' ((wt w A-g)/2)
    (by linarith [hp.left,hp.right]) (by linarith [hp.left,hp.right])
  rcases hp.optimal D hD with hd|hd <;> linarith [hp.left,hp.right]

lemma tailGap (hp : jump w A p = h) (ha : Mesh w A h) :
    ∀ i ∈ A \ before A p, jump w (A \ before A p) i ≤ w p := by
  intro i hi
  obtain ⟨hi,hne⟩ := mem_sdiff.mp hi
  have hpi : p ≤ i := le_of_not_gt (fun lt => hne (mem_filter.mpr ⟨hi,lt⟩))
  have hs : before A p ⊆ before A i := fun _ hj =>
    mem_filter.mpr ⟨(mem_filter.mp hj).1,lt_of_lt_of_le (mem_filter.mp hj).2 hpi⟩
  have hpre : before (A \ before A p) i = before A i \ before A p := by
    ext j
    simp only [before,mem_filter,mem_sdiff]
    tauto
  have hu := ha.upper i hi
  unfold jump at *
  rw [hpre]
  linarith [wt_sub w hs]

lemma prefixGap (hA : Side w A e) (hB : Side w B e)
    (hAB : Link w A B e) (hBA : Link w B A e)
    (hp : p ∈ A) (hp' : jump w A p = h)
    (_hq : q ∈ B) (_hpq : p ≤ q) :
    ∀ i ∈ before B q, jump w (before B q) i ≤
      max (wt w (before A p) + e) (wt w (before B q) - 2*h + 2*e) := by
  intro i hi
  obtain ⟨hi,hiq⟩ := mem_filter.mp hi
  have heq : before (before B q) i = before B i := by
    ext j
    simp only [before,mem_filter]
    exact ⟨fun hh => ⟨hh.1.1,hh.2⟩,fun hh => ⟨⟨hh.1,hh.2.trans hiq⟩,hh.2⟩⟩
  unfold jump
  rw [heq]
  rcases le_total i p with hip|hip
  · apply le_max_of_le_left
    have hi' := hBA i hi
    unfold jump at hi'
    linarith [before_le hA hip]
  apply le_max_of_le_right
  have ha := hAB p hp
  rw [hp'] at ha
  have hs : insert i (before B i) ⊆ before B q := by
    apply insert_subset (mem_filter.mpr ⟨hi,hiq⟩)
    exact fun _ hj => mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.trans hiq⟩
  have hh := wt_mono hB hs (before0 B q)
  rw [wt_insert w (by simp [before])] at hh
  linarith [before_le hB hip]

lemma four_bound (hA : Side w A e) (he : e ≤ 1/100)
    (hp : p ∈ A) (ha : Mesh w A h) (hp' : jump w A p = h)
    (hh : 1/4 < h) : 5*w p ≤ 9+h := by
  let T := A \ before A p
  have hT : T ⊆ A := sdiff_subset
  have ht : wt w T + wt w (before A p) = 9 := (wt_sub w (before0 A p)).trans hA.total
  have hp2 := ha.small hA he hp hp'
  unfold jump at hp'
  obtain ⟨j,hj⟩ := hA.exc
  have hex : ∃ k ∈ T, ∀ i ∈ T.erase k, w i ≤ 2+e := by
    by_cases hb : j ∈ T
    · exact ⟨j,hb,fun i hi => hj i (hT (mem_erase.mp hi).2) (mem_erase.mp hi).1⟩
    have hpt : p ∈ T := by simp [T,before,hp]
    exact ⟨p,hpt,fun i hi => hj i (hT (mem_erase.mp hi).2)
      (by intro hh; exact hb (hh ▸ (mem_erase.mp hi).2))⟩
  obtain ⟨j,hj,hu⟩ := hex
  have hc : 3 ≤ (T.erase j).card := by
    by_contra! h
    have hv : ((T.erase j).card:ℝ) ≤ 2 := by exact_mod_cast (by omega : (T.erase j).card ≤ 2)
    have hs := sum_le_card_nsmul (T.erase j) w (201/100) (fun i hi => by linarith [hu i hi])
    rw [nsmul_eq_mul] at hs
    change wt w (T.erase j) ≤ _ at hs
    linarith [wt_erase w hj,hA.bound j (hT hj)]
  obtain ⟨D,hd,hc'⟩ := exists_subset_card_eq hc
  have hf := tailFloor hA hp
  have hl : ∑ _ ∈ D, w p ≤ wt w D :=
    sum_le_sum fun _ hi => hf.2 _ (mem_erase.mp (hd hi)).2
  rw [sum_const,nsmul_eq_mul,hc'] at hl
  norm_num at hl
  linarith [wt_mono hA hd ((erase_subset j T).trans hT),hf.2 j hj,wt_erase w hj]

end E307.Tail9

