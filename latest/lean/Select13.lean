import Numeric13

/-! Fully finite tail-subset selection with explicit error. Total 13 on each side.
    The analytic estimate and its application to the original problem are separate. -/
open Finset
noncomputable section
namespace E307.Tail13

def floorOn (w : Weight) (U : Bag) (m : ℝ) : Prop :=
  0 ≤ m ∧ ∀ i ∈ U, m ≤ w i

def Choice (w : Weight) (A B : Bag) (e : ℝ) : Prop :=
  ∃ U ⊆ A, ∃ V ⊆ A, ∃ D ⊆ B, Disjoint U V ∧
  ∃ m n, floorOn w U m ∧ floorOn w V n ∧ good e (wt w U) (wt w V) m n (wt w D)

variable {A B T U V D : Bag} {w : Weight} {m n e g h d z : ℝ} {p q : ℕ}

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

lemma enough (hB : Side w B e) (he : 0 ≤ e)
    (hu : U ⊆ A) (hv : V ⊆ A) (hd : Disjoint U V)
    (hm : floorOn w U m) (hn : floorOn w V n) (hg : Mesh w B g)
    (hf : fill e (wt w U) (wt w V) m n g) : Choice w A B e := by
  obtain ⟨D,hD,hl,hh⟩ := hg.cover hB _ hf.1 hf.2.1
  exact ⟨U,hu,V,hv,D,hD,hd,m,n,hm,hn,hf.realize he hl hh⟩

lemma part_min (hA : Side w A e) (he1 : e ≤ 1/100) (hp : p ∈ A)
    (ht : T = A \ before A p) (hs : 10 ≤ wt w T)
    (pa : Partition w T U V d) :
    ∃ i ∈ V, floorOn w V (w i) ∧ w p ≤ w i ∧ w i ≤ 2+e ∧
      d ≤ w i ∧ (w i = w p ∨ w p + d ≤ w i) := by
  have hta : T ⊆ A := ht.symm ▸ (sdiff_subset : A \ before A p ⊆ A)
  have hv := pa.sub.trans hta
  have hv5 : 5 ≤ wt w V := by linarith [pa.left,pa.right,pa.nonneg]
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

set_option maxHeartbeats 1400000 in
lemma choose_aux (hA : Side w A e) (hB : Side w B e) (he : 0 ≤ e) (he1 : e ≤ 1/1000)
    (hAB : Link w A B e) (hBA : Link w B A e)
    (ha : Mesh w A h) (hb : Mesh w B g) (hgh : g ≤ h) :
    Choice w A B e ∨ Choice w B A e := by
  have he2 : e ≤ 1/100 := by linarith
  obtain ⟨p,hp,hp'⟩ := ha.witness
  obtain ⟨q,hq,hq'⟩ := hb.witness
  have hp2 := ha.small hA he2 hp hp'
  have hq2 := hb.small hB he2 hq hq'
  have g0 := hb.positive hB
  have hg := mesh_sum hA hB he2 hAB hBA ha hb
  have h1 := hAB p hp
  have h2 := hBA q hq
  unfold jump at hp' hq' h1 h2
  have h3 : h+g ≤ w p+e ∨ h+g ≤ w q+e := by
    rcases le_total p q with h|h
    · exact Or.inr (by linarith [before_le hB h])
    · exact Or.inl (by linarith [before_le hA h])
  have hr : h ≤ w p := by linarith [wt_nonneg hA (before0 A p)]
  have hs : g ≤ w q := by linarith [wt_nonneg hB (before0 B q)]
  let T := A \ before A p
  let W := B \ before B q
  have ht : T ⊆ A := sdiff_subset
  have hw : W ⊆ B := sdiff_subset
  have t0 : wt w T + wt w (before A p) = 13 := (wt_sub w (before0 A p)).trans hA.total
  have w0 : wt w W + wt w (before B q) = 13 := (wt_sub w (before0 B q)).trans hB.total
  obtain ⟨U,V,d,pa⟩ := partition hA ht
  obtain ⟨i,hi,fl,hri,hi2,hdi,casei⟩ :=
    part_min hA he2 hp (show T = _ from rfl) (by linarith) pa
  obtain ⟨D,hD,hD1,hD2⟩ :=
    three_late hB he2 (by linarith : wt w (before B q) ≤ 2+e) hq
  have lt := tailFloor hA hp
  have rt := tailFloor hB hq
  have ua := pa.small.trans ht
  have va := pa.sub.trans ht
  have sum : wt w V + wt w U = 13+h-w p := by linarith [pa.left]
  have cases := numeric he he1 g0.le hgh hg hr hp2 hs hq2 h3 sum
    pa.right pa.nonneg hri hi2 hdi casei hD1 hD2
  rcases cases with c|c|c|c
  · exact Or.inl (enough hB he va ua pa.dis.symm fl (lt.sub pa.small) hb c)
  · rw [sub_eq_of_eq_add (wt_erase w hi).symm] at c
    exact Or.inl (enough hB he ua ((erase_subset i V).trans va)
      (pa.dis.mono_right (erase_subset i V)) (lt.sub pa.small)
      (lt.sub ((erase_subset i V).trans pa.sub)) hb c)
  · have vu : wt w (A \ V) = wt w U + (w p-h) := by linarith [wt_sub w va,hA.total]
    rw [← vu] at c
    have dz : Disjoint V (A \ V) := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
    have f0 : floorOn w (A \ V) 0 :=
      ⟨le_rfl,fun j hj => (hA.pos j (mem_sdiff.mp hj).1).le⟩
    exact Or.inl ⟨V,va,A \ V,sdiff_subset,D,hD.trans hw,dz,w p,0,lt.sub pa.sub,f0,
      c.suffices_for_energy he⟩
  · have wd : wt w (W \ D) = 13+g-w q-wt w D := by linarith [wt_sub w (show D ⊆ W from hD)]
    rw [← wd] at c
    have dz : Disjoint D (W \ D) := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
    exact Or.inr (enough hA he (hD.trans hw) (sdiff_subset.trans hw) dz
      (rt.sub hD) (rt.sub sdiff_subset) ha c)

theorem tail_selection (hA : Side w A e) (hB : Side w B e)
    (he : 0 ≤ e) (he1 : e ≤ 1/1000) (hAB : Link w A B e) (hBA : Link w B A e) :
    Choice w A B e ∨ Choice w B A e := by
  obtain ⟨h,ha⟩ := hA.mesh
  obtain ⟨g,hb⟩ := hB.mesh
  rcases le_total g h with hle|hle
  · exact choose_aux hA hB he he1 hAB hBA ha hb hle
  · exact (choose_aux hB hA he he1 hBA hAB hb ha hle).symm

#print axioms tail_selection
end E307.Tail13
