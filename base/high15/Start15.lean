import Split13

/-! A starting bound for a possible 15 + 46 split. No search hypothesis.
    We reuse the common denominator API and the envelopes of the 13 + 48 proof. -/
namespace E307.Level15
open Finset E307.Level13
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096

theorem big46 {Q : Bag} (hq : Primes Q) (hc : Q.card = 46) (hl : ∀ p ∈ Q, 3 ≤ p) :
    15 * 2400^12 * (10^21)^2 < D Q := by
  let R := pool 3 212
  obtain ⟨hr, hd, _⟩ := pool_sound (lo := 3) (hi := 212) (k := 46)
    (d := 822891775397605193867790505717795363990583661334824624707314926098627967065375935455)
    (n := 1196298183550440145312196326313616948521818693257260616381131243231733374749344074396)
    (by decide) (by decide +kernel)
  have hv : (R \ Q).card = (Q \ R).card := by
    have h := card_sdiff_add_card_inter R Q
    have h' := card_sdiff_add_card_inter Q R
    change R.card = _ at hr
    rw [inter_comm,hr] at h
    omega
  have h1 : D (R \ Q) ≤ 212^(R \ Q).card := by
    apply prod_le_pow_card
    exact fun _ hp => (fits (lo := 3) (hi := 212) (mem_sdiff.mp hp).1).2.le
  have h2 : 212^(Q \ R).card ≤ D (Q \ R) := by
    apply pow_card_le_prod
    intro p hp
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hp
    exact le_of_not_gt (fun h => hn (covers (hq p hm) (hl p hm) h))
  have h3 : 15 * 2400^12 * (10^21)^2 < D R := by rw [show D R = _ from hd]; norm_num
  refine h3.trans_le ?_
  rw [← partsD R Q, ← partsD Q R, inter_comm]
  rw [hv] at h1
  exact Nat.mul_le_mul_right _ (h1.trans h2)

structure Start (P Q : Bag) : Prop where
  hp : Primes P
  hq : Primes Q
  cp : P.card = 15
  cq : Q.card = 46
  eq : mass P * mass Q = 1

variable {P Q : Bag} {z : ℕ}

theorem Start.disj (h : Start P Q) : Disjoint P Q := separated h.hp h.hq h.eq

theorem Start.lb (h : Start P Q) : 2 ≤ mass P + mass Q :=
  amgm h.eq (mass_nonneg P) (mass_nonneg Q)

theorem Start.even (h : Start P Q) : 2 ∈ P := by
  by_contra hn
  have oddD : D P % 2 = 1 := by
    have hc : Nat.Coprime 2 (D P) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro p hp
      exact (Nat.coprime_primes Nat.prime_two (h.hp p hp)).mpr (by rintro rfl; contradiction)
    have hd := Nat.prime_two.coprime_iff_not_dvd.mp hc
    omega
  have hnq : 2 ∉ Q := by
    intro h2
    have hd := dvdD h2
    rw [exchange h.hp h.hq h.eq] at hd
    have hx := parity oddD
    rw [h.cp] at hx
    omega
  have hc : (P ∪ Q).card = 61 := by rw [card_union_of_disjoint h.disj, h.cp, h.cq]
  have hu := primeUnion h.hp h.hq
  have hl : ∀ q ∈ P ∪ Q, 3 ≤ q := by
    intro q hq
    have hx := (hu q hq).two_le
    have h3 : q ≠ 2 := by rintro rfl; simp [hn,hnq] at hq
    omega
  have hh := cap61 hu hc hl
  rw [show mass (P ∪ Q) = mass P + mass Q from sum_union h.disj] at hh
  exact hh.not_ge h.lb

theorem Start.huge (h : Start P Q) : 15 * 2400^12 * (10^21)^2 < D Q := by
  apply big46 h.hq h.cq
  intro q hq
  have hx := (h.hq q hq).two_le
  have hne : q ≠ 2 := by
    rintro rfl
    exact disjoint_left.mp h.disj h.even hq
  omega


/-- Among any three distinct elements of P at least one is below 2400. -/
theorem Start.three (h : Start P Q) {a b p : ℕ}
    (ha : a ∈ P) (hb : b ∈ P.erase a) (hp : p ∈ (P.erase a).erase b)
    (hpa : p ≤ a) (hpb : p ≤ b) : p < 2400 := by
  have ht : ((P.erase a).erase b).erase p ⊆ P :=
    (erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))
  have hd := Disjoint.mono_left ht h.disj
  have hc : (((P.erase a).erase b).erase p ∪ Q).card = 58 := by
    rw [card_union_of_disjoint hd, card_erase_of_mem hp, card_erase_of_mem hb,
        card_erase_of_mem ha, h.cp, h.cq]
  have hu := cap58 (primeUnion (h.hp.sub ht) h.hq) hc
  rw [show mass (((P.erase a).erase b).erase p ∪ Q) =
      mass (((P.erase a).erase b).erase p) + mass Q from sum_union hd] at hu
  by_contra! hbig
  have aux : ∀ n : ℕ, p ≤ n → 1 / (n : ℚ) ≤ 1/2400 := by
    intro n hn
    exact one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast hbig.trans hn)
  linarith only [hu, splitMass ha, splitMass hb, splitMass hp, h.lb, aux a hpa,
    aux b hpb, aux p le_rfl]

theorem Start.height (h : Start P Q) (hz : ∀ p ∈ P, p ≤ z) : 10^21 < z := by
  have h2 := h.even
  have cn : (P.erase 2).card = 14 := by rw [card_erase_of_mem h2, h.cp]
  obtain ⟨a, ha, ha'⟩ := Finset.exists_max_image (P.erase 2) (fun t => t)
    (card_pos.mp (by omega))
  have ca : ((P.erase 2).erase a).card = 13 := by rw [card_erase_of_mem ha, cn]
  obtain ⟨b, hb, hb'⟩ := Finset.exists_max_image ((P.erase 2).erase a) (fun t => t)
    (card_pos.mp (by omega))
  have ap := (mem_erase.mp ha).2
  have bp : b ∈ P.erase a := mem_erase.mpr
    ⟨(mem_erase.mp hb).1, (mem_erase.mp (mem_erase.mp hb).2).2⟩
  have small : D (((P.erase 2).erase a).erase b) ≤ 2400^12 := by
    have cb : (((P.erase 2).erase a).erase b).card = 12 := by
      rw [card_erase_of_mem hb, ca]
    rw [← cb]
    apply prod_le_pow_card
    intro p hp
    obtain ⟨npb,hm⟩ := mem_erase.mp hp
    obtain ⟨npa,hm'⟩ := mem_erase.mp hm
    have mem : p ∈ (P.erase a).erase b :=
      mem_erase.mpr ⟨npb,mem_erase.mpr ⟨npa,(mem_erase.mp hm').2⟩⟩
    exact (h.three ap bp mem (ha' p hm') (hb' p hm)).le
  have prodP : D P ≤ 2400^12 * z * z * 2 := by
    rw [← splitD h2, ← splitD ha, ← splitD hb]
    exact Nat.mul_le_mul_right 2 (Nat.mul_le_mul
      (Nat.mul_le_mul small (hz b (mem_erase.mp bp).2)) (hz a ap))
  have m : mass P ≤ 15/2 := by
    calc
      mass P ≤ ∑ _ ∈ P, (1 : ℚ)/2 := by
        apply sum_le_sum
        intro p hp
        exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (h.hp p hp).two_le)
      _ = _ := by norm_num [h.cp]
  have nu : 2 * D Q ≤ D P * 15 := by
    rw [exchange h.hp h.hq h.eq]
    have rat : 2 * (N P : ℚ) ≤ D P * 15 := by
      rw [← ratio h.hp]
      linarith only [mul_le_mul_of_nonneg_left m (posD' h.hp).le]
    exact_mod_cast rat
  by_contra! le
  have up := prodP.trans (Nat.mul_le_mul_right 2
    (Nat.mul_le_mul (Nat.mul_le_mul_left (2400^12) le) le))
  linarith only [nu, up, h.huge]

theorem start15 (hp : Primes P) (hq : Primes Q) (cp : P.card = 15)
    (cq : Q.card = 46) (e : mass P * mass Q = 1) (hz : ∀ p ∈ P, p ≤ z) :
    2 ∈ P ∧ 10^21 < z := by
  have h : Start P Q := ⟨hp,hq,cp,cq,e⟩
  exact ⟨h.even,h.height hz⟩

#print axioms start15
end E307.Level15

