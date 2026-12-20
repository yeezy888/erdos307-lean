import Three

/-! The next case. These inequalities depend only on the Lean-checked
    tables, not on any output of the interval search. -/
namespace E307
open Finset
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1600000

theorem posM (p : ℕ) (hp : p ∈ M) : 0 < p := by
  have h := (fits (lo := 7) (hi := 1289) hp).1
  omega

theorem miss_prod {W : Bag} {k : ℕ} (h : (M \ W).card ≤ k) :
    D (M \ W) ≤ 1300^k := by
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 1300) h)
  apply prod_le_pow_card
  intro p hp
  have h' := (fits (lo := 7) (hi := 1289) (mem_sdiff.mp hp).1).2
  omega

theorem small_max_prod {Q : Bag} (hq : Primes Q) (hl : ∀ q ∈ Q, 7 ≤ q)
    (hc : Q.card ≤ 208) (hs : 119999/100000 ≤ mass Q) (hsmall : ∀ q ∈ Q, q ≤ 10^6) :
    D (M \ Q) ≤ 10^94 ∧ D (M \ Q) * D (Q \ M) ≤ 10^292 := by
  have hi : 175 ≤ (Q ∩ M).card := by
    by_contra! h
    have H := cut (lo := 7) (hi := 1061) (by decide) (by decide)
      (hq.sub (show Q ∩ M ⊆ Q from inter_subset_left)) (fun p hp => hl p (mem_inter.mp hp).1)
    rw [table1061.1] at H
    have H' := tail (A := Q \ M) (b := 1289) (by decide) (by
      intro p hp
      obtain ⟨hm, hn⟩ := mem_sdiff.mp hp
      exact le_of_not_gt (fun h' => hn (covers (hq p hm) (hl p hm) h')))
    have ha : ((Q ∩ M).card : ℚ) ≤ 174 := by exact_mod_cast (show (Q ∩ M).card ≤ 174 by omega)
    have hb : ((Q \ M).card : ℚ) + (Q ∩ M).card ≤ 208 := by
      exact_mod_cast (card_sdiff_add_card_inter Q M).trans_le hc
    push_cast at H H'
    linarith only [ha, hb, H, H', partsMass Q M, hs, table1061.2]
  have hm := card_sdiff_add_card_inter M Q
  rw [inter_comm, pool205.1] at hm
  have hh := miss_prod (show (M \ Q).card ≤ 30 by omega)
  have hx : D (Q \ M) ≤ (10^6)^33 := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)^6)
      (show (Q \ M).card ≤ 33 by have := card_sdiff_add_card_inter Q M; omega))
    apply prod_le_pow_card
    exact fun p hp => hsmall p (mem_sdiff.mp hp).1
  exact ⟨hh.trans (by decide +kernel), (Nat.mul_le_mul hh hx).trans (by decide +kernel)⟩

theorem large_max_prod {W : Bag} (hw : Primes W) (hl : ∀ p ∈ W, 7 ≤ p)
    (hc : W.card = 207) (hs : 119999/100000 ≤ mass W)
    (hsmall : ∀ p ∈ W, p ≤ 10^24) :
    D (M \ W) ≤ 10^57 ∧ D (M \ W) * D (W \ M) ≤ 10^131 := by
  let I := W ∩ M
  let X := W \ M
  let A := X.filter (· ≤ 5000)
  let B := X \ A
  let C := X ∩ A
  have hI : I ⊆ W := inter_subset_left
  have hX : X ⊆ W := sdiff_subset
  have hC : C ⊆ X := inter_subset_left
  have hB : B ⊆ X := sdiff_subset
  have hlC : ∀ p ∈ C, 1289 ≤ p := by
    intro p hp
    obtain ⟨hm, hn⟩ := mem_sdiff.mp (hC hp)
    exact le_of_not_gt (fun h' => hn (covers (hw p hm) (hl p hm) h'))
  have hbM := tail (A := B) (b := 5000) (by decide) (by
    intro p hp
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hp
    exact le_of_not_gt (fun h' => hn (mem_filter.mpr ⟨hm,h'.le⟩)))
  have hcount : B.card + C.card + I.card = 207 :=
    (congrArg (· + I.card) (card_sdiff_add_card_inter X A)).trans
      ((card_sdiff_add_card_inter W M).trans hc)
  have hcount' : (B.card : ℚ) + C.card + I.card = 207 := by exact_mod_cast hcount
  have hsum : 119999/100000 ≤ mass B + mass C + mass I := by
    change 119999/100000 ≤ mass (X \ A) + mass (X ∩ A) + mass (W ∩ M)
    rw [partsMass, show X = W \ M from rfl,partsMass]
    exact hs
  have hbc : B.card ≤ 2 := by
    by_contra! hh
    have hb : 3 ≤ (B.card : ℚ) := by exact_mod_cast (show 3 ≤ B.card by omega)
    have hrem : mass (W \ B) + mass B = mass W := by
      have h := partsMass W B
      rwa [show W ∩ B = B by ext p; exact ⟨fun h ↦ (mem_inter.mp h).2, fun h ↦ mem_inter.mpr ⟨hX (hB h),h⟩⟩] at h
    have hrem' : ((W \ B).card : ℚ) + B.card = 207 := by
      have h := card_sdiff_add_card_inter W B
      rw [show W ∩ B = B by ext p; exact ⟨fun h ↦ (mem_inter.mp h).2, fun h ↦ mem_inter.mpr ⟨hX (hB h),h⟩⟩, hc] at h
      exact_mod_cast h
    have HH := cut (lo := 7) (hi := 1280) (by decide) (by decide)
      (hw.sub (show W \ B ⊆ W from sdiff_subset)) (fun p hp => hl p (mem_sdiff.mp hp).1)
    rw [pool204.1] at HH
    push_cast at HH hbM
    linarith only [hrem,hrem', HH, pool204.2,hb,hbM,hs]
  have hmc : (M \ W).card + I.card = 205 := by
    have h := card_sdiff_add_card_inter M W
    rwa [inter_comm, pool205.1] at h
  have hp : D X ≤ (10^24)^B.card * 5000^C.card := by
    have h1 : D B ≤ (10^24)^B.card :=
      prod_le_pow_card _ _ _ (fun p hh => hsmall p (hX (hB hh)))
    have h2 : D C ≤ 5000^C.card := by
      apply prod_le_pow_card
      exact fun p hh => (mem_filter.mp (mem_inter.mp hh).2).2
    have he : D B * D C = D X := partsD X A
    exact he.symm.trans_le (Nat.mul_le_mul h1 h2)
  have hh : B.card = 0 ∨ B.card = 1 ∨ B.card = 2 := by omega
  rcases hh with e | e | e
  · have hi : 187 ≤ I.card := by
      by_contra! h
      have HI := cut (lo := 7) (hi := 1151) (by decide) (by decide)
        (hw.sub hI) (fun p h' => hl p (hI h'))
      have HC := cut (lo := 1289) (hi := 1451) (by decide) (by decide)
        (hw.sub (hC.trans hX)) hlC
      rw [table1151.1] at HI
      rw [table1451.1] at HC
      have ha : (I.card : ℚ) ≤ 186 := by exact_mod_cast (show I.card ≤ 186 by omega)
      have eh : (B.card : ℚ) = 0 := by exact_mod_cast e
      push_cast at HI HC
      linarith only [hcount', hsum, hbM, ha, eh, HI, HC, table1151.2, table1451.2]
    have hm := miss_prod (show (M \ W).card ≤ 18 by omega)
    rw [e] at hp
    have hx := hp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide : 0 < (5000 : ℕ)) (show C.card ≤ 20 by omega)))
    exact ⟨hm.trans (by decide +kernel), (Nat.mul_le_mul hm hx).trans (by decide +kernel)⟩
  · have hi : 190 ≤ I.card := by
      by_contra! h
      have HI := cut (lo := 7) (hi := 1171) (by decide) (by decide)
        (hw.sub hI) (fun p h' => hl p (hI h'))
      have HC := cut (lo := 1289) (hi := 1429) (by decide) (by decide)
        (hw.sub (hC.trans hX)) hlC
      rw [table1171.1] at HI
      rw [table1429.1] at HC
      have ha : (I.card : ℚ) ≤ 189 := by exact_mod_cast (show I.card ≤ 189 by omega)
      have eh : (B.card : ℚ) = 1 := by exact_mod_cast e
      push_cast at HI HC
      linarith only [hcount', hsum, hbM, ha, eh, HI, HC, table1171.2, table1429.2]
    have hm := miss_prod (show (M \ W).card ≤ 15 by omega)
    rw [e] at hp
    have hx := hp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide : 0 < (5000 : ℕ)) (show C.card ≤ 16 by omega)))
    exact ⟨hm.trans (by decide +kernel), (Nat.mul_le_mul hm hx).trans (by decide +kernel)⟩
  · have hi : 194 ≤ I.card := by
      by_contra! h
      have HI := cut (lo := 7) (hi := 1201) (by decide) (by decide)
        (hw.sub hI) (fun p h' => hl p (hI h'))
      have HC := cut (lo := 1289) (hi := 1381) (by decide) (by decide)
        (hw.sub (hC.trans hX)) hlC
      rw [table1201.1] at HI
      rw [table1381.1] at HC
      have ha : (I.card : ℚ) ≤ 193 := by exact_mod_cast (show I.card ≤ 193 by omega)
      have eh : (B.card : ℚ) = 2 := by exact_mod_cast e
      push_cast at HI HC
      linarith only [hcount', hsum, hbM, ha, eh, HI, HC, table1201.2, table1381.2]
    have hm := miss_prod (show (M \ W).card ≤ 11 by omega)
    rw [e] at hp
    have hx := hp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide : 0 < (5000 : ℕ)) (show C.card ≤ 11 by omega)))
    exact ⟨hm.trans (by decide +kernel), (Nat.mul_le_mul hm hx).trans (by decide +kernel)⟩

end E307
