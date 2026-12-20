import Control
import Barrier

/-! A lower bound for the three-prime branch of Erdős problem 307. -/

namespace E307
open Finset
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1000000

theorem double_barrier {Q : Bag} (hq : Primes Q)
    (he : (6 - 5 * mass Q) * (D Q : ℚ) = 36) {z : ℕ} (hz : z ∈ Q)
    {H T A B F C Z : ℕ}
    (hH : D (M \ Q.erase z) ≤ H) (hT : D (M \ Q.erase z) * D (Q.erase z \ M) ≤ T)
    (hc1 : Upper (mass M) A F) (hc2 : Upper (mass M) B C)
    (hA : 2*T ≤ A) (hZ0 : 82*F*T ≤ Z) (hB : 2*(T*Z) ≤ B) (hC : 72*C*H^2 < 10^535) :
    False := by
  let W := Q.erase z
  let t := D (M \ W) * D (W \ M)
  have hz0 := (hq z hz).pos
  have hz' : (0 : ℚ) < z := by exact_mod_cast hz0
  have hw : Primes W := hq.sub (erase_subset z Q)
  have hm : ∀ p ∈ M, 0 < p := by
    intro p hp
    have h : 7 ≤ p := (fits (lo := 7) (hi := 1289) hp).1
    omega
  have hclr : Clears (mass M) (mass W) t :=
    clear_sdiff hm (fun p hp => (hw p hp).pos)
  have ht : 0 < t := Nat.mul_pos
    (Finset.prod_pos (fun p hp => hm p (mem_sdiff.mp hp).1))
    (Finset.prod_pos (fun p hp => (hw p (mem_sdiff.mp hp).1).pos))
  change D (M \ W) ≤ H at hH
  change t ≤ T at hT
  have hM := pool205.2.1
  have hv : 0 < 6 - 5 * mass Q :=
    pos_of_mul_pos_left (by rw [he]; norm_num) (posD' hq).le
  have ed : (6 - 5 * mass Q) * ((D W : ℚ) * z) = 36 := by
    rw [← Nat.cast_mul, splitD hz, he]
  have eb : (6 - 5 * mass Q) * (z : ℚ) ≤ 36 := by
    have hd : (1 : ℚ) ≤ D W := by exact_mod_cast (show 1 ≤ D W from posD hw)
    have h := mul_le_mul_of_nonneg_left hd (mul_pos hv hz').le
    linarith only [h, ed]
  have em : mass W + 1 / (z : ℚ) = mass Q := splitMass hz
  have ev : 0 < 6 - 5 * mass W := by
    linarith only [em, hv, one_div_pos.mpr hz']
  have el : (6 - 5 * mass W) * (z : ℚ) ≤ 41 := by
    have hu := congrArg (fun x : ℚ => x * (z : ℚ)) em
    have hu' : (mass W + 1 / (z : ℚ)) * z = mass Q * z := hu
    rw [add_mul, one_div, inv_mul_cancel₀ hz'.ne'] at hu'
    linarith only [hu', eb]
  have hsmall : 2*t ≤ A :=
    (Nat.mul_le_mul_left 2 hT).trans hA
  have hZ : z ≤ Z := by
    have hr := first_step hc1 hclr ht hsmall hz0 ev el
    exact hr.trans ((Nat.mul_le_mul_left _ hT).trans hZ0)
  have hclr' : Clears (mass M) (mass Q) (t*z) := by
    rw [← em]
    exact hclr.extend hz0
  have htZ : 2*(t*z) ≤ B :=
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hT hZ)).trans hB
  have hD := last_step hc2 hclr' ht htZ hz0 hv ed
  have hbal : D M * t = D W * D (M \ W)^2 := prod_balance M W
  have hfin : D M ≤ 72 * C * (H)^2 := by
    apply Nat.le_of_mul_le_mul_right _ ht
    rw [hbal]
    calc
      _ ≤ (72 * C * t) * (H)^2 := Nat.mul_le_mul hD (Nat.pow_le_pow_left hH 2)
      _ = _ := by ring
  exact (not_le_of_gt hC) (hM.trans hfin)

theorem no_short_Q {Q : Bag} (hq : Primes Q) (hl : ∀ q ∈ Q, 7 ≤ q) (hc : Q.card ≤ 206)
    (hs : 119999/100000 ≤ mass Q) (he : (6 - 5 * mass Q) * (D Q : ℚ) = 36) :
    False := by
  have hne : Q.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at hs
    norm_num [mass] at hs
  obtain ⟨z,hz,hmax⟩ := exists_max_image Q (fun p => p) hne
  obtain ⟨hH,hT⟩ := comparison hq hl hc hs hz hmax
  obtain ⟨_,_,hc1,hc2⟩ := pool205
  exact double_barrier hq he hz (Z := 10^262) hH hT hc1 hc2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- No restriction on the size of any prime or on how the sets overlap. -/
theorem three_force_211 (P Q : Finset ℕ) (hp : Primes P) (hq : Primes Q)
    (h3 : P.card = 3) (e : mass P * mass Q = 1) : 211 ≤ (P ∪ Q).card := by
  by_contra! h
  obtain ⟨hc,hl,hs,he⟩ := shapeQ hp hq h3 e (by omega)
  rw [card_union_of_disjoint (separated hp hq e)] at h
  exact no_short_Q hq hl (by omega) hs he

/-- Symmetric statement with the original sums written out. -/
theorem three_symmetric (P Q : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (h3 : P.card = 3 ∨ Q.card = 3)
    (e : (∑ p ∈ P, 1 / (p : ℚ)) * (∑ q ∈ Q, 1 / (q : ℚ)) = 1) :
    211 ≤ (P ∪ Q).card := by
  rcases h3 with h | h
  · exact three_force_211 P Q hp hq h e
  · rw [union_comm]
    exact three_force_211 Q P hq hp h (by rw [mul_comm]; exact e)

end E307
#print axioms E307.three_symmetric
