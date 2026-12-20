import FourData

namespace E307
open Finset
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096

theorem compare64 {U : Bag} (hu : Primes U) (hl : ∀ p ∈ U, 5 ≤ p) (hc : U.card ≤ 64)
    (hm : 118923/100000 ≤ mass U) :
    56 ≤ (U ∩ R).card ∧ ∀ p ∈ U, p ≤ 40000 := by
  constructor
  · by_contra! hh
    have H := cut (lo := 5) (hi := 271) (by decide) (by decide)
      (hu.sub (show U ∩ R ⊆ U from inter_subset_left)) (fun p hp => hl p (mem_inter.mp hp).1)
    rw [pool55.1] at H
    have H' := tail (A := U \ R) (b := 331) (by decide) (by
      intro p hp
      obtain ⟨hp', hn⟩ := mem_sdiff.mp hp
      exact le_of_not_gt (fun h' => hn (covers (hu p hp') (hl p hp') h')))
    have ha : ((U ∩ R).card : ℚ) ≤ 55 := by exact_mod_cast (show (U ∩ R).card ≤ 55 by omega)
    have hb : ((U \ R).card : ℚ) + (U ∩ R).card ≤ 64 := by
      exact_mod_cast (card_sdiff_add_card_inter U R).trans_le hc
    push_cast at H H'
    linarith only [ha,hb,H,H',partsMass U R,hm,pool55.2]
  · intro p hp
    by_contra! hh
    have hcut := cut (lo := 5) (hi := 317) (by decide) (by decide)
      (hu.sub (erase_subset p U)) (fun r hr => hl r (mem_erase.mp hr).2)
    rw [pool63.1] at hcut
    have hpc : ((U.erase p).card : ℚ) ≤ 63 := by
      exact_mod_cast (show (U.erase p).card ≤ 63 by rw [card_erase_of_mem hp]; omega)
    have hb : 1 / (p : ℚ) ≤ 1/40000 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hh.le)
    push_cast at hcut
    linarith only [hm, splitMass hp, hpc, hb, hcut, pool63.2]

theorem four_bounds {Q : Bag} (hc : Q.card ≤ 62) {r f : ℕ}
    (hu : Primes (insert r (insert f Q))) (hl : ∀ p ∈ insert r (insert f Q), 5 ≤ p)
    (hm : 118923/100000 ≤ mass (insert r (insert f Q))) :
    D (R \ Q) ≤ 10^26 ∧ D (R \ Q) * D (Q \ R) ≤ 10^63 := by
  let U := insert r (insert f Q)
  have huc : U.card ≤ 64 := by
    have ha := card_insert_le r (insert f Q)
    have hb := card_insert_le f Q
    unfold U
    omega
  obtain ⟨hi, hmax⟩ := compare64 hu hl huc hm
  have his : U ∩ R ⊆ insert r (insert f (Q ∩ R)) := by
    intro p hp
    obtain ⟨hh, hr⟩ := mem_inter.mp hp
    simp only [U, mem_insert] at hh
    simp only [mem_insert, mem_inter]
    tauto
  have hqc : 54 ≤ (Q ∩ R).card := by
    have h := (card_le_card his).trans (card_insert_le r (insert f (Q ∩ R)))
    have h' := card_insert_le f (Q ∩ R)
    change 56 ≤ (U ∩ R).card at hi
    omega
  have h1 : (R \ Q).card ≤ 10 := by
    have h := card_sdiff_add_card_inter R Q
    rw [inter_comm R Q, pool64.1] at h
    omega
  have h2 : (Q \ R).card ≤ 8 := by
    have h := card_sdiff_add_card_inter Q R
    omega
  have hh : D (R \ Q) ≤ 331^10 := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 331) h1)
    apply Finset.prod_le_pow_card
    intro p hp
    exact (fits (lo := 5) (hi := 331) (mem_sdiff.mp hp).1).2.le
  have hx : D (Q \ R) ≤ 40000^8 := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 40000) h2)
    apply Finset.prod_le_pow_card
    intro p hp
    exact hmax p (mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mp hp).1))
  exact ⟨hh.trans (by decide +kernel), (Nat.mul_le_mul hh hx).trans (by decide +kernel)⟩

end E307
