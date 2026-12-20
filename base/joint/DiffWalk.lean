import DiffCore
import Obstructions

/-! Identification of the odd walk used by the three modular obstructions. -/
namespace E307.Diff
open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {x y a b u v p q K t : ℕ}


theorem sizeN {S : Bag} (hs : Primes S) :
    2 * N S ≤ S.card * D S ∧ S.card < D S := by
  constructor
  · have hb : 2 * N S ≤ ∑ _p ∈ S, D S := by
      rw [N,mul_sum]
      apply sum_le_sum
      intro p hp
      exact (Nat.mul_le_mul_right _ (hs p hp).two_le).trans_eq ((mul_comm _ _).trans (splitD hp))
    simpa using hb
  · have ht : 2^S.card ≤ D S := pow_card_le_prod S id _ (fun p hp => (hs p hp).two_le)
    exact Nat.lt_two_pow_self.trans_le ht

theorem more {S : Bag} (hs : Primes S) (h : 0<N S) : 1 < D S := by
  have hz : 0<S.card := by
    by_contra! he
    rw [card_eq_zero.mp (show S.card=0 by omega)] at h
    simp [N] at h
  exact (show 1 ≤ S.card from hz).trans_lt (sizeN hs).2

theorem evens (x j : ℕ) :
    ∃ t : ℕ, (walk x (2*j)).1^2 = 1+(x+2)*t := by
  induction j with
  | zero => exact ⟨0,by simp [walk]⟩
  | succ j ih =>
    let a := (walk x (2*j)).1
    let b := (walk x (2*j+1)).1
    let c := (walk x (2*j+2)).1
    have hh : c+a=(x+2)*b := by
      unfold a b c
      simp only [walk,Joint.step]
      ring
    have hl : a ≤ c := by
      unfold a c
      simp only [walk,Joint.step]
      omega
    obtain ⟨t,ht⟩ := ih
    change a^2=1+(x+2)*t at ht
    have he : c-a+a=c := Nat.sub_add_cancel hl
    refine ⟨t+(c-a)*b,?_⟩
    rw [Nat.mul_succ]
    change c^2=1+(x+2)*(t+(c-a)*b)
    nlinarith only [ht,congrArg (fun u => (c-a)*u) hh,congrArg (fun u => u*(c+a)) he]

theorem odds (x j : ℕ) : walk x (2*j+1) = Joint.ab x j := by
  induction j with
  | zero => simp [walk,Joint.ab,Joint.step]; omega
  | succ j ih =>
    rw [show 2*j.succ+1=2*j+1+1+1 by omega,walk,walk,ih,Joint.ab]

theorem not_even (pq : Nat.Prime q) (ha : 1<a)
    (ey : q=(x+1)*a^2+1) {j : ℕ} (hj : walk x (2*j)=(a,b)) : False := by
  obtain ⟨t,ht⟩ := evens x j
  rw [hj] at ht
  change a^2=1+(x+2)*t at ht
  have hd : x+2 ∣ q := ⟨1+(x+1)*t,by rw [ey,ht];ring⟩
  have hh := (pq.dvd_iff_eq (show x+2 ≠ 1 by omega)).mp hd
  have h1 := Nat.mul_le_mul_left (x+1) (show 4 ≤ a^2 by nlinarith)
  omega

theorem not_first {S : Bag} (hs : Primes S) (hx : 0<x) (ha : D S=x+2)
    (he : N S=x*D S+(x+1)) : False := by
  obtain ⟨hm,hc⟩ := sizeN hs
  rw [ha] at hc he hm
  have h1 := Nat.mul_le_mul_right (x+2) (show S.card≤x+1 by omega)
  nlinarith only [hm,h1,he,hx,Nat.zero_le (x^2)]

theorem make_branch {S T : Bag} (hs : Primes S) (ht : Primes T) (hx : 0<x)
    (hy : 1 < D S)
    (hn : N S=x*D S+D T) (hn' : N T+D T=D S)
    (pp : Nat.Prime p) (pq : Nat.Prime q)
    (ep : p=D T^2+D S*N T) (eq : q=(x+1)*D S^2+1)
    (path : ∃ n, walk x n = (D S,D T)) :
    ∃ j, Joint.Branch x j S T := by
  obtain ⟨n,hw⟩ := path
  obtain ⟨j,he|he⟩ := Nat.even_or_odd' n
  · rw [he] at hw
    exact (not_even pq hy eq hw).elim
  rw [he,odds] at hw
  have hj : 0<j := by
    by_contra! h0
    rw [show j=0 by omega,Joint.ab] at hw
    have ha : D S = x+2 := (congrArg Prod.fst hw.symm)
    have hb : D T = x+1 := (congrArg Prod.snd hw.symm)
    exact not_first hs hx ha (by rw [hn,hb])
  refine ⟨j,hj,hs,ht,by rw [hw],by rw [hw],by rw [hw];exact hn,by rw [hw];exact hn',?_,?_⟩
  · rw [hw,Joint.Pval]
    change Nat.Prime (D T^2+D S*(D S-D T))
    rw [show D S-D T=N T by omega,← ep]
    exact pp
  · rw [hw,Joint.Qval]
    rw [eq] at pq
    exact pq

#print axioms make_branch
end E307.Diff
