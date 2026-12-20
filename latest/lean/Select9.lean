import Margins9

/-!
Finite selection theorem at total weight 9. All sides are finite, and the
error in the joint-prefix condition is explicit. No analytic sieve assumed.
-/
open Finset
noncomputable section
namespace E307.Tail9

variable {A B D : Bag} {w : Weight} {S m n e J d z : ℝ} {p q : ℕ} {a b : Params}

lemma Row.bridge (ha : Row w A S d m n) (he : 0 ≤ e)
    (hd : D ⊆ B \ before B q) (hj : 0 ≤ J)
    (gap : ∀ i ∈ before B q, jump w (before B q) i ≤ J)
    (right : 2*wt w D ≤ S-2) (left : S+4-m-n ≤ 4*(wt w D+wt w (before B q)))
    (width : 8+4*J ≤ S+m+n+8*e)
    (mx : 8+3*d ≤ S+2*m+2*e) (my : 8-3*d ≤ S+2*n+2*e) :
    Choice w A B e := by
  have db := hd.trans (sdiff_subset : B \ before B q ⊆ B)
  by_cases hl : S+4-m-n ≤ 4*wt w D
  · exact ha.fixed he db ⟨hl,by linarith,mx,my⟩
  obtain ⟨C,hc,low,high⟩ := cover_aux (before B q) w hj gap
    ((S+4-m-n)/4-wt w D) (by linarith) (by linarith)
  have dd : Disjoint D C := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hd hx)).2 (hc hy)
  have hz : wt w (D ∪ C) = wt w D+wt w C := sum_union dd
  exact ha.fixed he (union_subset db (hc.trans (before0 B q))) ⟨by linarith,by linarith,mx,my⟩

def leftEnd (b : Params) := 13/4-b.r/2-b.P

lemma Bound.pick (hb : Bound w B e q b) (hz : 0 ≤ z) (hz' : z ≤ 9-b.P) :
    ∃ D ⊆ B \ before B q, z ≤ wt w D ∧ wt w D ≤ z+b.r := by
  have ht := wt_sub w (before0 B q)
  rw [hb.side.total,hb.pref] at ht
  have hg := tailGap hb.peak hb.mesh
  rw [hb.r] at hg
  exact cover_aux _ w (by linarith [hb.facts.p0,hb.facts.sum,hb.facts.h0]) hg z hz (by linarith)

set_option maxHeartbeats 1900000 in
lemma GapData.natural (h : GapData a b e) :
    0 ≤ leftEnd b ∧ leftEnd b ≤ 9-b.P ∧ leftEnd b + b.r ≤ 7/2 ∧ b.r-2*b.P < 3/8 := by
  have h1 := h.link
  have h2 := h.high
  have h3 := h.sharp
  have he := h.small
  have h4 := h.g
  have h5 := h.fb.sum
  have h6 := h.h
  unfold leftEnd
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma GapData.gap (h : GapData a b e) (ha : Bound w A e p a) (hb : Bound w B e q b)
    (hAB : Link w A B e) (hBA : Link w B A e) (hpq : p ≤ q) :
    ∀ i ∈ before B q, jump w (before B q) i ≤ (1+a.r)/4+2*e := by
  intro i hi
  have hu := prefixGap ha.side hb.side hAB hBA ha.mem ha.peak hb.mem hpq i hi
  rw [ha.pref,hb.pref] at hu
  apply hu.trans
  apply max_le
  · linarith [h.p',h.fa.sum,h.pos]
  · linarith [h.h,h.g,h.sharp,h.fb.sum,h.fa.sum,h.fa.p0,h.small,h.pos]

set_option maxHeartbeats 2300000 in
lemma GapData.basic (h : GapData a b e) (ha : Bound w A e p a) (hb : Bound w B e q b)
    (gap : ∀ i ∈ before B q, jump w (before B q) i ≤ (1+a.r)/4+2*e)
    (hd : D ⊆ B \ before B q)
    (lo : leftEnd b ≤ wt w D) (hi : wt w D ≤ 7/2)
    (alt : a.P-a.d ≤ 1/3 ∨ wt w D ≤ 13/4) : Choice w A B e := by
  have hp := h.p
  have hp0 := h.fa.p0
  have hr := h.fa.sum
  have hx := h.fa.x0
  have hd0 := h.fa.d0
  have hd1 := h.fa.d1
  have he := h.pos
  have hh := h.h
  have hu := h.hmax
  have hj : 0 ≤ (1+a.r)/4+2*e := by linarith
  by_cases ht : b.P + wt w D ≤ 7/2
  · apply ha.full.whole h.pos hb hd
    unfold leftEnd at lo
    exact ⟨by linarith,by linarith,by linarith [h.fa.u1,h.ord,h.link,h.fb.sum,h.g,h.small],by linarith [h.fa.u0,h.ord]⟩
  have hz := hb.pref
  by_cases ht' : a.P-a.d ≤ 1/3
  · exact ha.back.bridge h.pos hd hj gap (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
  have hq := alt.resolve_left ht'
  exact ha.tail.bridge h.pos hd hj gap (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 2800000 in
lemma GapData.last (h : GapData a b e) (ha : Bound w A e p a) (hb : Bound w B e q b)
    (gap : ∀ i ∈ before B q, jump w (before B q) i ≤ (1+a.r)/4+2*e)
    (hpd : 1/3 < a.P-a.d) (hxq : 2*b.P < b.r) : Choice w A B e := by
  have cap := h.cap hxq
  have h1 := h.link
  have h2 := h.high
  have h3 := h.sharp
  have he := h.small
  have he0 := h.pos
  have h4 := h.g
  have h5 := h.fb.sum
  have h6 := h.h
  have hp := h.p
  have hr := h.fa.sum
  have hx := h.fa.x0
  have hd0 := h.fa.d0
  have width := h.natural.2.2.2
  have lo : 0 ≤ leftEnd b - a.x/4 := by unfold leftEnd;linarith
  have hi : leftEnd b - a.x/4 ≤ 9-b.P := by unfold leftEnd;linarith
  obtain ⟨D,hD,hL,hU⟩ := hb.pick lo hi
  have top : wt w D ≤ 13/4 := by unfold leftEnd at hU;linarith
  by_cases hm : leftEnd b ≤ wt w D
  · exact h.basic ha hb gap hD hm (by linarith) (Or.inr top)
  apply ha.shift.whole h.pos hb hD
  unfold leftEnd at hL hm
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩


theorem Fail.contradiction (f : Fail w A B e) (ha : Bound w A e p a) (hb : Bound w B e q b)
    (hAB : Link w A B e) (hBA : Link w B A e)
    (hpq : p ≤ q) (hrq : a.r ≤ b.r+e) : False := by
  have h := f.bounds ha hb hAB hpq hrq
  have gap := h.gap ha hb hAB hBA hpq
  obtain ⟨l,u,r,_⟩ := h.natural
  obtain ⟨D,hD,hl,hu⟩ := hb.pick l u
  apply f.left
  by_cases hx : a.P-a.d ≤ 1/3
  · exact h.basic ha hb gap hD hl (by linarith) (Or.inl hx)
  by_cases hy : 2*b.P < b.r
  · exact h.last ha hb gap (lt_of_not_ge hx) hy
  exact h.basic ha hb gap hD hl (by linarith) (Or.inr (by unfold leftEnd at hu;linarith))

/-- An explicit finite alternative. The two input sets have total weight nine
each. Gate is the single-prime estimate with a real prefix; Choice gives the
two-block estimate directly, with lower bounds or the common real tag. -/
theorem tail_selection (hA : Side w A e) (hB : Side w B e)
    (he : 0 ≤ e) (he1 : e ≤ 1/10000)
    (hAB : Link w A B e) (hBA : Link w B A e)
    (inc : ∀ i ∈ A ∪ B, ∀ j ∈ A ∪ B, i ≤ j → w i ≤ w j + e) :
    Choice w A B e ∨ Choice w B A e ∨ Gate w A B e ∨ Gate w B A e := by
  by_contra! hn
  obtain ⟨l,r,s,t⟩ := hn
  have f : Fail w A B e := ⟨l,r,s,t,he,he1⟩
  obtain ⟨p,a,ha⟩ := Bound.mkOfSide hA (by linarith)
  obtain ⟨q,b,hb⟩ := Bound.mkOfSide hB (by linarith)
  have hp : p ∈ A ∪ B := mem_union.mpr (Or.inl ha.mem)
  have hq : q ∈ A ∪ B := mem_union.mpr (Or.inr hb.mem)
  rcases le_total p q with h|h
  · exact f.contradiction ha hb hAB hBA h (by rw [← ha.r,← hb.r]; exact inc p hp q hq h)
  · exact f.flip.contradiction hb ha hBA hAB h (by rw [← ha.r,← hb.r]; exact inc q hq p hp h)

#print axioms tail_selection
end E307.Tail9

