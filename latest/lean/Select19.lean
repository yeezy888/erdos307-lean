import Weights19

/-! The two-sided selection step for the 15/16 counting estimate.
The inputs are two independently normalized sides. The analytic estimate is separate. -/
open Finset
noncomputable section
namespace E307.Dec19
variable {A B C U V : Bag} {w : Weight} {e g h d z : ℝ} {p q : ℕ}

def bound (a z : ℝ) : ℝ := max (a+z) (3*a - 3*z/2)
def Good (e a b z : ℝ) : Prop :=
  bound a z + bound b z ≤ 2*(a+b) - 2 + 12*e

def Choice (w : Weight) (A B : Bag) (e : ℝ) : Prop :=
  ∃ U ⊆ A, ∃ V ⊆ A, ∃ D ⊆ B, Disjoint U V ∧ Good e (wt w U) (wt w V) (wt w D)

lemma via_window {a b : ℝ} (he : 0 ≤ e)
    (h1 : (a+b)/3+2/3 ≤ z+4*e)
    (h2 : 4+2*(a-b) ≤ z+4*e) (h3 : 4+2*(b-a) ≤ z+4*e)
    (h4 : z ≤ (a+b)/2-1+4*e) : Good e a b z := by
  unfold Good bound
  rcases max_choice (a+z) (3*a-3*z/2) with ha|ha <;>
    rcases max_choice (b+z) (3*b-3*z/2) with hb|hb <;>
    rw [ha,hb] <;> linarith

lemma lateChoice (he0 : 0 ≤ e) (hA : Side w A e) (hB : Side w B e) (he : e ≤ 1/100)
    (hAB : Link w A B e) (hBA : Link w B A e)
    (hb : Mesh w B g) (pa : Partition w A U V d)
    (hd : 3/2-g/2+2*e < d) (hd1 : 1 < d)
    (hp : p ∈ V) (hm : ∀ i ∈ V, p ≤ i) (hr : w p < 1+d/2)
    (hg : 1-w p/6 < g) (_hr2 : w p ≤ 2+e) :
    ∃ D ⊆ B, 6-w p/3-4*e ≤ wt w D ∧ wt w D ≤ 7-w p/2+4*e := by
  have h0 := pa.preBound hA hp hm (by linarith)
  obtain ⟨q,hq,hq'⟩ := hb.witness
  have h1 := hBA q hq
  rw [hq'] at h1
  have hpq : p < q := by
    by_contra! hh
    linarith [before_le hA hh]
  have h2 := hAB p (pa.sub hp)
  unfold jump at h2
  have h3 := before_le hB hpq.le
  have h4 := hb.small hB he hq hq'
  have hg0 := hb.positive hB
  unfold jump at hq'
  obtain ⟨D,hD,hl,hu⟩ := three_late hB he (by linarith : wt w (before B q) ≤ 2+e) hq
  have h5 := hA.pos p (pa.sub hp)
  exact ⟨D,hD,by linarith,by linarith⟩

lemma selectAux (hA : Side w A e) (hB : Side w B e) (he0 : 0 ≤ e) (he : e ≤ 1/100)
    (hAB : Link w A B e) (hBA : Link w B A e)
    (ha : Mesh w A h) (hb : Mesh w B g) (hgh : g ≤ h) :
    Choice w A B e ∨ Choice w B A e := by
  have hs := mesh_sum hA hB he hAB hBA ha hb
  have hg : g ≤ 1+e := by linarith
  have hg0 := hb.positive hB
  obtain ⟨U,V,d,pa,hle⟩ := partition hA he h ha
  have hu := pa.left
  have hv := pa.right
  have hd0 := pa.nonneg
  by_cases hd : d ≤ 3/2-g/2+2*e
  · let l := max 6 (4+2*d)
    have h1 : 6 ≤ l := le_max_left _ _
    have h2 : 4+2*d ≤ l := le_max_right _ _
    have h3 : l+g ≤ 7+4*e := by
      unfold l
      rcases max_choice (6:ℝ) (4+2*d) with hm|hm <;> rw [hm] <;> linarith
    obtain ⟨D,hD,hl,hh⟩ := hb.cover hB l (by linarith) (by linarith)
    exact Or.inl ⟨U,pa.small,V,pa.sub,D,hD,pa.dis,
      via_window he0 (by linarith) (by linarith) (by linarith) (by linarith)⟩
  push Not at hd
  have hd1 : 1 < d := by linarith
  have hvne : V.Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh, wt_empty] at hv
    linarith
  obtain ⟨p,hp,hm⟩ := exists_min_image V id hvne
  have hr0 := pa.minimal hA hp
  have hr2 := hA.two he pa.sub (by linarith) hp hm
  have hdel := wt_erase w hp
  have hvsub := (erase_subset p V).trans pa.sub
  by_cases hr : 1+d/2 ≤ w p
  · obtain ⟨U',V',s,pb,hs'⟩ := partition hB he g hb
    have hsmall := pb.left
    have hbig := pb.right
    have hs0 := pb.nonneg
    exact Or.inr ⟨U',pb.small,V',pb.sub,V.erase p,hvsub,pb.dis,
      via_window he0 (by linarith) (by linarith) (by linarith) (by linarith)⟩
  push Not at hr
  have hx : ∃ D ⊆ B, 6-w p/3-4*e ≤ wt w D ∧ wt w D ≤ 7-w p/2+4*e := by
    rcases le_or_gt g (1-w p/6) with hsm|hbg
    · obtain ⟨D,hD,hl,hh⟩ := hb.cover hB (6-w p/3) (by linarith) (by linarith)
      exact ⟨D,hD,by linarith,by linarith⟩
    exact lateChoice he0 hA hB he hAB hBA hb pa hd hd1 hp hm hr hbg hr2
  obtain ⟨D,hD,hl,hh⟩ := hx
  exact Or.inl ⟨U,pa.small,V.erase p,hvsub,D,hD,pa.dis.mono_right (erase_subset p V),
    via_window he0 (by linarith) (by linarith) (by linarith) (by linarith)⟩

theorem two_sided_selection (hA : Side w A e) (hB : Side w B e)
    (he0 : 0 ≤ e) (he : e ≤ 1/100) (hAB : Link w A B e) (hBA : Link w B A e) :
    Choice w A B e ∨ Choice w B A e := by
  obtain ⟨h,ha⟩ := hA.mesh
  obtain ⟨g,hb⟩ := hB.mesh
  rcases le_total g h with hle|hle
  · exact selectAux hA hB he0 he hAB hBA ha hb hle
  · exact (selectAux hB hA he0 he hBA hAB hb ha hle).symm

#print axioms two_sided_selection
end E307.Dec19

