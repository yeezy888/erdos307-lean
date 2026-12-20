import Split13

/-! First branch, independent of the heights of both final primes. -/
namespace E307.Level13
open Finset
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

def HighWitness (G Q : Bag) : Prop :=
  Primes G ∧ Primes Q ∧ Disjoint G Q ∧ G.card = 11 ∧ Q.card = 48 ∧ 2 ∈ G ∧
  2-1/797-1/10^7 ≤ mass G + mass Q ∧
  94/100 < mass G ∧ mass G < 1062/1000 ∧
  ∀ p ∈ G, ∃ k : ℕ, D Q * p = N Q + k*p^2

theorem high {P Q : Bag} {x z : ℕ} (h : WithMax P Q z)
    (hx : x ∈ P.erase z) (hx' : 797 ≤ x) : HighWitness ((P.erase z).erase x) Q := by
  let G := (P.erase z).erase x
  have hs : G ⊆ P := (erase_subset _ _).trans (erase_subset _ _)
  have hg := h.hp.sub hs
  have hd := Disjoint.mono_left hs h.toStart.disj
  have hc : G.card = 11 := by unfold G; rw [card_erase_of_mem hx,h.dozen]
  have h2 : 2 ∈ G := mem_erase.mpr ⟨by omega,h.left⟩
  have hsum : mass G + 1/(x:ℚ) + 1/(z:ℚ) = mass P := by
    rw [show mass G + 1/(x:ℚ) = _ from splitMass hx,splitMass h.hz]
  have hf := cap59 (primeUnion hg h.hq) (by rw [card_union_of_disjoint hd,hc,h.cq])
  rw [show mass (G ∪ Q) = mass G + mass Q from sum_union hd] at hf
  have hx0 : 1/(x:ℚ) ≤ 1/797 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hx')
  have hu : mass P + mass Q < 2003607/1000000 := by
    linarith only [hf,hx0,h.small,hsum]
  have h1 := mul_le_mul_of_nonneg_left hu.le (mass_nonneg P)
  have hl : 9413/10000 < mass P := by
    by_contra! h0
    nlinarith only [h1,h.eq,h0,sq_nonneg (mass P - 9413/10000)]
  have hr : mass P < 1062/1000 := by
    by_contra! h0
    nlinarith only [h1,h.eq,h0,sq_nonneg (mass P - 1062/1000)]
  refine ⟨hg,h.hq,hd,hc,h.cq,h2,?_,?_,?_,?_⟩
  · change _ ≤ mass G + _
    linarith only [h.toStart.lb,hsum,hx0,h.small]
  · change _ < mass G
    linarith only [hl,hsum,hx0,h.small]
  · change mass G < _
    have u : 0 ≤ 1/(x:ℚ) := by positivity
    have v : 0 ≤ 1/(z:ℚ) := by positivity
    linarith only [hr,hsum,u,v]
  · intro p hp
    have hp' := hs hp
    refine ⟨N (P.erase p),?_⟩
    have e := exchange h.hq h.hp ((mul_comm _ _).trans h.eq)
    rw [exchange h.hp h.hq h.eq,addN h.hp hp',← e,← splitD hp']
    ring

end E307.Level13

