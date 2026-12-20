import Shape

namespace E307
open Finset
set_option exponentiation.threshold 4096

theorem many_inside {Q : Bag} (hq : Primes Q) (hl : ∀ q ∈ Q, 7 ≤ q) (hc : Q.card ≤ 206)
    (hs : 119999/100000 ≤ mass Q) : 187 ≤ (Q ∩ M).card := by
  by_contra! h
  have H := cut (lo := 7) (hi := 1130) (by decide) (by decide)
    (hq.sub (show Q ∩ M ⊆ Q from inter_subset_left)) (fun p hp => hl p (mem_inter.mp hp).1)
  rw [pool186.1] at H
  have H' := tail (A := Q \ M) (b := 1289) (by decide) (by
    intro p hp
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hp
    exact le_of_not_gt (fun h' => hn (covers (hq p hm) (hl p hm) h')))
  have ha : ((Q ∩ M).card : ℚ) ≤ 186 := by exact_mod_cast (show (Q ∩ M).card ≤ 186 by omega)
  have hb : ((Q \ M).card : ℚ) + (Q ∩ M).card ≤ 206 := by
    exact_mod_cast (card_sdiff_add_card_inter Q M).trans_le hc
  push_cast at H H'
  linarith only [ha, hb, H, H', partsMass Q M, hs, pool186.2]

theorem one_outside {Q : Bag} (hq : Primes Q) (hl : ∀ q ∈ Q, 7 ≤ q) (hc : Q.card ≤ 206)
    (hs : 119999/100000 ≤ mass Q) {z : ℕ} (hz : z ∈ Q) (hmax : ∀ p ∈ Q, p ≤ z) :
    ∀ p ∈ Q.erase z, p ≤ 4000 := by
  let A := Q.filter (· ≤ 4000)
  have ha : A ⊆ Q := filter_subset _ _
  have hsize : 205 ≤ (Q ∩ A).card := by
    by_contra! h
    have H := cut (lo := 7) (hi := 1280) (by decide) (by decide)
      (hq.sub (show Q ∩ A ⊆ Q from inter_subset_left)) (fun p hp => hl p (mem_inter.mp hp).1)
    rw [pool204.1] at H
    have H' := tail (A := Q \ A) (b := 4000) (by decide) (by
      intro p hp
      obtain ⟨hm, hn⟩ := mem_sdiff.mp hp
      exact le_of_not_gt (fun h' => hn (mem_filter.mpr ⟨hm, h'.le⟩)))
    have h1 : ((Q ∩ A).card : ℚ) ≤ 204 := by exact_mod_cast (show (Q ∩ A).card ≤ 204 by omega)
    have h2 : ((Q \ A).card : ℚ) + (Q ∩ A).card ≤ 206 := by
      exact_mod_cast (card_sdiff_add_card_inter Q A).trans_le hc
    push_cast at H H'
    linarith only [h1, h2, H, H', partsMass Q A, hs, pool204.2]
  intro p hp
  obtain ⟨hne, hm⟩ := mem_erase.mp hp
  by_contra! hf
  have hz' := hf.trans_le (hmax p hm)
  have hpair : ({p,z} : Bag) ⊆ Q \ A := by
    intro r hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact mem_sdiff.mpr ⟨hm, fun ht => hf.not_ge (mem_filter.mp ht).2⟩
    · exact mem_sdiff.mpr ⟨hz, fun ht => hz'.not_ge (mem_filter.mp ht).2⟩
  have hh : 2 ≤ (Q \ A).card := by simpa [hne] using card_le_card hpair
  have := card_sdiff_add_card_inter Q A
  omega

theorem comparison {Q : Bag} (hq : Primes Q) (hl : ∀ q ∈ Q, 7 ≤ q) (hc : Q.card ≤ 206)
    (hs : 119999/100000 ≤ mass Q) {z : ℕ} (hz : z ∈ Q) (hmax : ∀ p ∈ Q, p ≤ z) :
    D (M \ Q.erase z) ≤ 10^60 ∧ D (M \ Q.erase z) * D (Q.erase z \ M) ≤ 10^128 := by
  let W := Q.erase z
  have hi := many_inside hq hl hc hs
  have he : Q ∩ M ⊆ insert z (W ∩ M) := by
    intro p hp
    by_cases h : p = z
    · simp [h]
    · obtain ⟨h1,h2⟩ := mem_inter.mp hp
      exact mem_insert_of_mem (mem_inter.mpr ⟨mem_erase.mpr ⟨h,h1⟩,h2⟩)
  have hw : 186 ≤ (W ∩ M).card := by
    have := (card_le_card he).trans (card_insert_le z (W ∩ M))
    omega
  have h1 : (M \ W).card ≤ 19 := by
    have h := card_sdiff_add_card_inter M W
    rw [inter_comm M W, pool205.1] at h
    omega
  have h2 : (W \ M).card ≤ 19 := by
    have h3 : W.card + 1 = Q.card := card_erase_add_one hz
    have := card_sdiff_add_card_inter W M
    omega
  have hh : D (M \ W) ≤ 1300^19 := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 1300) h1)
    apply prod_le_pow_card
    intro p hp
    have ht : p < 1289 := (fits (lo := 7) (hi := 1289) (mem_sdiff.mp hp).1).2
    omega
  have hx : D (W \ M) ≤ 4000^19 := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 4000) h2)
    apply prod_le_pow_card
    exact fun p hp => one_outside hq hl hc hs hz hmax p (mem_sdiff.mp hp).1
  exact ⟨hh.trans (by decide +kernel), (Nat.mul_le_mul hh hx).trans (by decide +kernel)⟩

theorem shapeQ {P Q : Bag} (hp : Primes P) (hq : Primes Q) (ht : P.card = 3)
    (e : mass P * mass Q = 1) (hc : (P ∪ Q).card ≤ 212) :
    Q.card % 2 = 0 ∧ (∀ q ∈ Q, 7 ≤ q) ∧ 119999/100000 ≤ mass Q ∧
      (6 - 5 * mass Q) * (D Q : ℚ) = 36 := by
  obtain ⟨g,hg,hp',hd,hn⟩ := shape hp hq ht e hc
  have hgp : Nat.Prime g := hp g (by rw [hp']; simp)
  have hpar : D Q % 2 = 1 := by have := hgp.eq_two_or_odd; omega
  have hqc := parity hpar
  rw [card_union_of_disjoint (separated hp hq e)] at hc
  have hlow : ∀ p ∈ Q, 7 ≤ p := by
    intro p h
    have hh := hq p h
    have ho := hh.eq_two_or_odd
    have h2 := hh.two_le
    have hne : p ∉ P := fun hh' => disjoint_left.mp (separated hp hq e) hh' h
    rw [hp'] at hne
    simp at hne
    have h5 : p ≠ 5 := by
      intro h5
      have hd' := dvdD h
      rw [h5,hd] at hd'
      omega
    omega
  have he : (6 - 5 * mass Q) * (D Q : ℚ) = 36 := by
    have his := ratio hq
    rw [hn] at his
    rw [hd] at his ⊢
    push_cast at his ⊢
    linarith only [his]
  refine ⟨by omega, hlow, ?_, he⟩
  have hbound : (5000000 : ℚ) ≤ D Q := by
    exact_mod_cast (show 5000000 ≤ D Q by omega)
  apply (mul_le_mul_iff_left₀ (posD' hq)).mp
  linarith only [he,hbound]

end E307
