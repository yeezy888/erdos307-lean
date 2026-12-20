import Slices9

/-! Numeric obstructions under failure of all elementary choices.
The A witness precedes the B witness in the asymmetric part.
-/
open Finset
noncomputable section
namespace E307.Tail9

structure Fail (w : Weight) (A B : Bag) (e : ℝ) : Prop where
  left : ¬Choice w A B e
  right : ¬Choice w B A e
  gate : ¬Gate w A B e
  gate' : ¬Gate w B A e
  pos : 0 ≤ e
  small : e ≤ 1/10000

variable {A B D : Bag} {w : Weight} {e : ℝ} {p q : ℕ} {a b : Params}

lemma Fail.flip (f : Fail w A B e) : Fail w B A e :=
  ⟨f.right,f.left,f.gate',f.gate,f.pos,f.small⟩

lemma Fail.bad (f : Fail w A B e) (ha : Bound w A e p a) (hb : Bound w B e q b) :
    ¬Fit (9-a.P) a.d a.x a.r b.h ∧
    ¬Fit (9-a.P-a.x) (a.x-a.d) a.r a.r b.h ∧
    ¬Fit 9 (a.d-a.P) a.x 0 b.h := by
  have h := ha.facts
  have he := f.small
  have h1 := h.cap
  have h2 := h.x1
  have h3 := h.h0
  have h4 := h.p0
  have h5 := h.sum
  have h6 := h.x0
  exact ⟨fun t => f.left (ha.tail.grid f.pos hb.side hb.mesh (by linarith) (by linarith) t),
    fun t => f.left (ha.remove.grid f.pos hb.side hb.mesh (by linarith) (by linarith) t),
    fun t => f.left (ha.back.grid f.pos hb.side hb.mesh (by linarith) (by linarith) t)⟩

set_option maxHeartbeats 2500000 in
lemma Fail.gaps (f : Fail w A B e) (ha : Bound w A e p a) (hb : Bound w B e q b) :
    1+a.h < 4*b.h := by
  by_contra! h
  obtain ⟨h0,p0,eq,cap,four,_,_,d0,d1,x0,_,sw⟩ := ha.facts
  obtain ⟨t,r,k⟩ := f.bad ha hb
  have hh : 1/4 < a.h := by
    by_contra! hn
    apply f.right (hb.full.grid f.pos ha.side ha.mesh (by norm_num) (by norm_num) _)
    exact ⟨by linarith,by linarith [hb.facts.u1],by linarith [hb.facts.u0]⟩
  have fail₁ : 1-a.P+2*a.x < 3*a.d := by
    by_contra! hc
    exact t ⟨by linarith,by linarith,by linarith⟩
  have same : a.x=a.r := by
    rcases sw with hs|hs
    · exact hs
    · exfalso;linarith
  have fail₂ : 1+a.h < 3*(a.r-a.d) := by
    by_contra! hc
    exact r ⟨by linarith,by linarith,by linarith⟩
  have hr : 1+a.h < a.r := by linarith
  have fail₃ : 1 < 3*(a.P-a.d) := by
    by_contra! hc
    exact k ⟨by linarith,by linarith [f.small],by linarith⟩
  have strong : 1+2*a.h < a.r := by linarith
  apply f.right (hb.prefix_mod f.pos ha _)
  have hl := four hh
  exact ⟨by linarith,by linarith [f.pos],by linarith [hb.facts.u1],by linarith [hb.facts.u0]⟩

structure GapData (a b : Params) (e : ℝ) : Prop where
  fa : Facts a e
  fb : Facts b e
  pos : 0 ≤ e
  small : e ≤ 1/10000
  link : a.h ≤ b.P + e
  ord : a.r ≤ b.r+e
  h : 4/9 < a.h
  g : 1/3 < b.h
  sharp : 3*b.r+2*b.P < 13/2
  high : 1 + b.r < 4*a.h
  hmax : a.h ≤ 1+e
  p : a.P < 1/2
  p' : 3*a.P ≤ 1+a.h+3*e
  cap : 2*b.P < b.r → a.x < b.P+1/2

set_option maxHeartbeats 3600000 in
lemma Fail.bounds (f : Fail w A B e) (ha : Bound w A e p a) (hb : Bound w B e q b)
    (hAB : Link w A B e) (hpq : p ≤ q) (hrq : a.r ≤ b.r+e) : GapData a b e := by
  have ab := f.gaps ha hb
  have ba := f.flip.gaps hb ha
  have he := f.small
  have he0 := f.pos
  have ah := ha.facts.sum
  have bg := hb.facts.sum
  have h : 1/3 < a.h := by linarith
  have g : 1/3 < b.h := by linarith
  have four := hb.facts.four (by linarith)
  have hy : a.h ≤ b.P+e := by
    have h0 := hAB p ha.mem
    rw [ha.peak] at h0
    linarith [before_le hb.side hpq,hb.pref]
  have sharp : 3*b.r+2*b.P < 13/2 := by
    by_contra! hn
    apply f.left (ha.prefix_mod f.pos hb _)
    exact ⟨by linarith,by linarith,by linarith [ha.facts.u1],by linarith [ha.facts.u0]⟩
  have high : 1 + b.r < 4*a.h := by
    by_contra! hn
    obtain ⟨t,_,k⟩ := f.flip.bad hb ha
    have x0 := hb.facts.x0
    have d1 := hb.facts.d1
    have d0 := hb.facts.d0
    have h₁ : 1-b.P+2*b.x < 3*b.d := by
      by_contra! hc
      exact t ⟨by linarith,by linarith,by linarith⟩
    exact k ⟨by linarith,by linarith,by linarith⟩
  have h' : 4/9 < a.h := by linarith
  have cap₀ : a.P < 1/2 := by
    by_contra! hn
    exact f.gate' (hb.gate_from ha (by linarith) (by linarith) (by linarith)
      (by linarith [hb.facts.x0]))
  refine ⟨ha.facts,hb.facts,he0,he,hy,hrq,h',g,sharp,high,by linarith,cap₀,by linarith,?_⟩
  intro hh
  by_contra! hx
  exact f.gate (ha.gate_from hb (by linarith) (by linarith) (by linarith) (by linarith))

end E307.Tail9

