import Quadratic

namespace E307.CF
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 4096

theorem prefix58 : (pool 2 277).card = 58 ∧ mass (pool 2 277) < 1998741/1000000 := by
  let d := (tally (candidates 2 277)).1
  let n := (tally (candidates 2 277)).2
  have h : ((candidates 2 277).length, tally (candidates 2 277)) = (58,d,n) := by decide +kernel
  obtain ⟨hc,_,hm⟩ := pool_sound (by decide) h
  refine ⟨hc,?_⟩
  have hd : 0 < (d : ℚ) := by exact_mod_cast (by decide +kernel : 0 < d)
  apply (mul_lt_mul_iff_right₀ hd).mp
  rw [hm]
  have hb : 1000000 * n < 1998741 * d := by decide +kernel
  have hb' : 1000000 * (n : ℚ) < 1998741 * d := by exact_mod_cast hb
  linarith only [hb']

theorem inside {W : Bag} (hw : Primes W) (hc : W.card = 59)
    (hs : 2-2/(B0 : ℚ) ≤ mass W) : W ⊆ ps.toFinset := by
  intro p hp
  apply covers (lo := 2) (hi := 800) (hw p hp) (hw p hp).two_le
  by_contra! h
  have ht := cut (lo := 2) (hi := 277) (by decide) (by decide)
    (hw.sub (erase_subset p W)) (fun j hj => (hw j (mem_erase.mp hj).2).two_le)
  rw [card_erase_of_mem hp,hc,prefix58.1] at ht
  have he : (1 : ℚ)/p ≤ 1/800 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)
  norm_num at ht
  unfold B0 at hs
  push_cast at hs
  linarith only [ht,he,splitMass hp,prefix58.2,hs]

theorem total : D ps.toFinset = Z := by
  have hn : ps.Nodup := List.nodup_range.filter _
  have hp : ∀ i ∈ ps, 0 < i := by
    intro i hi
    exact (by decide : 0 < 2).trans_le (fits (lo := 2) (hi := 800) (List.mem_toFinset.mpr hi)).1
  exact (tally_sound _ hn hp).1

theorem dvd_of_sub {A B : Bag} (h : A ⊆ B) : D A ∣ D B := by
  have he := partsD B A
  rw [inter_eq_right.mpr h] at he
  exact he ▸ dvd_mul_left _ _

theorem weights {W : Bag} (hw : Primes W) (hsub : W ⊆ ps.toFinset) :
    (Z : ℚ)*mass W = ((∑ p ∈ W, wt p : ℕ) : ℚ) := by
  unfold mass
  rw [mul_sum,Nat.cast_sum]
  apply sum_congr rfl
  intro p hp
  have hd : p ∣ Z := by rw [← total]; exact dvdD (hsub hp)
  have hp' : (0 : ℚ) < p := by exact_mod_cast (hw p hp).pos
  rw [mul_one_div,div_eq_iff hp'.ne']
  exact_mod_cast (Nat.div_mul_cancel hd).symm

def All := Pass (suffix 0) 59 0

theorem certificates (certs : All) {W : Bag} (hw : Primes W) (hc : W.card = 59)
    (hs : 2-2/(B0 : ℚ) ≤ mass W) :
    ∃ m A B : ℕ, Gate m A B ∧ (Z : ℚ)*mass W=m ∧ D W ∣ Z := by
  have hsub := inside hw hc hs
  let m := ∑ p ∈ W, wt p
  have hm : (Z : ℚ)*mass W = m := weights hw hsub
  have hgoal : enough m := by
    have h0 : (0 : ℚ) < B0 := by unfold B0; norm_num
    have h1 := mul_le_mul_of_nonneg_right hs h0.le
    rw [sub_mul,div_mul_cancel₀ _ h0.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℚ) Z)
    rw [← mul_assoc _ (mass W),hm] at h2
    unfold enough
    have h3 : (2*(B0 : ℚ)-2)*Z ≤ (m : ℚ)*B0 := by linarith only [h2]
    rw [← show ((2*B0-2 : ℕ) : ℚ) = 2*(B0 : ℚ)-2 by
      rw [Nat.cast_sub (by decide : 2 ≤ 2*B0)]; push_cast; rfl] at h3
    exact_mod_cast h3
  have hlist : ∀ p ∈ W, p ∈ suffix 0 := fun p hp => List.mem_toFinset.mp (hsub hp)
  have ht := certs W hlist hc
  rw [zero_add] at ht
  obtain ⟨A,B,h⟩ := ht hgoal
  exact ⟨m,A,B,h,hm,by rw [← total]; exact dvd_of_sub hsub⟩

theorem partition_gap {P Q W : Bag} {u v : ℕ} (hp : Primes P) (hq : Primes Q)
    (e : mass P * mass Q = 1) (hc : (P ∪ Q).card = 61) (hu : u ∉ W) (hv : v ∉ W)
    (hlt : u < v) (hu0 : 0 < u) (h : P ∪ Q = insert u (insert v W)) :
    mass (P ∩ W) + mass (Q ∩ W) = mass W ∧
    5 * N (P ∩ W) ≤ 6 * D (P ∩ W) ∧
    0 < 1 - mass (P ∩ W) * mass (Q ∩ W) ∧
    (1 - mass (P ∩ W) * mass (Q ∩ W)) * u ≤ 12/5 := by
  have hd := separated hp hq e
  have hsub : W ⊆ P ∪ Q := by rw [h]; exact (subset_insert _ _).trans (subset_insert _ _)
  have hw : P ∩ W ∪ Q ∩ W = W := by
    ext p
    simp only [mem_union,mem_inter]
    constructor
    · tauto
    · intro hh
      have := mem_union.mp (hsub hh)
      tauto
  have hm : mass (P ∩ W) + mass (Q ∩ W) = mass W := by
    exact (show mass (P ∩ W) + mass (Q ∩ W) = mass (P ∩ W ∪ Q ∩ W)
      from (Finset.sum_union (hd.mono inter_subset_left inter_subset_left)).symm).trans (congrArg mass hw)
  have hh : Primes (P ∪ Q) := fun p hm => (mem_union.mp hm).elim (hp p) (hq p)
  have hsum : mass P + mass Q < 20259/10000 := by
    have h1 := small66 hh (by omega)
    exact (show mass (P ∪ Q) = mass P + mass Q from sum_union hd) ▸ h1
  have he : mass W + (1/(u : ℚ) + 1/(v : ℚ)) = mass P + mass Q := by
    have ht : mass (P ∪ Q) = mass P + mass Q := sum_union hd
    rw [h] at ht
    have hu' : u ∉ insert v W := by simp [hlt.ne,hu]
    unfold mass at ht ⊢
    rw [sum_insert hu',sum_insert hv] at ht
    linarith only [ht]
  have hub : (0 : ℚ) < u := by exact_mod_cast hu0
  have hvb : (u : ℚ) ≤ v := by exact_mod_cast hlt.le
  have hml : mass (P ∩ W) ≤ mass P := mass_mono inter_subset_left
  refine ⟨hm,?_,?_⟩
  · have hl := reciprocal_gap (u := 84/100) (r := 20259/10000) (show mass Q * mass P = 1 by rw [mul_comm,e])
      (mass_nonneg Q) (by rw [add_comm]; exact hsum.le) (by norm_num) (by norm_num)
    have hle : mass (P ∩ W) ≤ 6/5 := by linarith only [hl,hml,hsum]
    have hg : Primes (P ∩ W) := hp.sub inter_subset_left
    have hn := mul_le_mul_of_nonneg_left hle (posD' hg).le
    rw [ratio hg] at hn
    exact_mod_cast (show 5*(N (P ∩ W) : ℚ) ≤ 6 * D (P ∩ W) by linarith only [hn])
  · rw [← hm] at he
    exact removal_gap (mass_nonneg _) (mass_nonneg _) hml (mass_mono inter_subset_left) e
      hsum.le he (one_div_pos.mpr hub) (one_div_pos.mpr (hub.trans_le hvb)) hub le_rfl
      (one_div_le_one_div_of_le hub hvb)


theorem one_side (certs : All) {P Q W : Bag} {u v : ℕ} (hp : Primes P) (hq : Primes Q)
    (e : mass P * mass Q = 1) (hc : (P ∪ Q).card = 61) (hu : u ∉ W) (hv : v ∉ W)
    (hlt : u < v) (h : P ∪ Q = insert u (insert v W)) (hwc : W.card = 59)
    (hlarge : B0 ≤ u) (hdu : 5*u ≤ 12*D W) (hdw : D W ≤ 253*10^111)
    (hvp : v ∈ P) : D (P ∪ Q) < 10^346 := by
  have hu0 := (by decide : 0 < B0).trans_le hlarge
  obtain ⟨hw,hs,_⟩ := necessary61 hp hq e hu hv hlt.ne h hwc
    (by decide : 0 < B0) hlarge (hlarge.trans hlt.le)
  obtain ⟨m,A,B,gate,he,hdz⟩ := certificates certs hw hwc hs
  obtain ⟨hm,hga,hpos,hcap⟩ := partition_gap hp hq e hc hu hv hlt hu0 h
  rw [← hm] at he
  let G := P ∩ W
  have hg : Primes G := hp.sub inter_subset_left
  have hsub : G ⊆ W := inter_subset_right
  have hgu : u ≤ 32*10^58*D G := by
    by_cases hh : D G ≤ 2*10^54
    · have hx := forced gate he (dvd_trans (dvd_of_sub hsub) hdz) (posD hg)
        hga hh (ratio hg) hpos hcap
      exact hx.trans (Nat.mul_le_mul_right _ (by decide +kernel))
    · omega
  have hgs : G ⊆ P.erase v := by
    intro p hh
    obtain ⟨h1,h2⟩ := mem_inter.mp hh
    exact mem_erase.mpr ⟨fun he => hv (he ▸ h2),h1⟩
  have hd := separated hp hq e
  have hmul : D (P.erase v)*D Q = D W * u := by
    have he' : P.erase v ∪ Q = insert u W := by
      have hn := disjoint_left.mp hd hvp
      ext p
      have hx : p ∈ P ∪ Q ↔ p ∈ insert u (insert v W) := by rw [h]
      simp only [mem_union,mem_insert] at hx
      simp only [mem_union,mem_erase,mem_insert]
      by_cases heq : p = v
      · subst p
        simp [hn,hlt.ne',hv]
      · tauto
    rw [← show D (P.erase v ∪ Q) = D (P.erase v)*D Q from
      prod_union (hd.mono_left (erase_subset _ _)),he']
    unfold D
    rw [prod_insert hu,mul_comm]
  have hq' : D Q ≤ 253*10^111*(32*10^58) := by
    apply Nat.le_of_mul_le_mul_right _ (posD hg)
    calc
      _ = D G * D Q := by ring
      _ ≤ D (P.erase v)*D Q := Nat.mul_le_mul_right _ (Nat.le_of_dvd (posD
        (hp.sub (erase_subset v P))) (dvd_of_sub hgs))
      _ = D W * u := hmul
      _ ≤ 253*10^111*(32*10^58*D G) := Nat.mul_le_mul hdw hgu
      _ = _ := by ring
  have hv' : 1000 ≤ v := (show 1000 ≤ B0 by decide).trans (hlarge.trans hlt.le)
  have hx := (tail_side61 hp hq e hc hvp hv').2
  have h1 := Nat.mul_le_mul_right (D Q) hx
  have h2 := Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hq' 2)
  rw [show D (P ∪ Q) = D P * D Q from prod_union hd]
  rw [mul_assoc, mul_assoc 6, ← sq] at h1
  omega

theorem height_of_certificates (certs : All) (P Q : Bag)
    (hp : Primes P) (hq : Primes Q) (hc : (P ∪ Q).card = 61)
    (e : mass P * mass Q = 1) : D (P ∪ Q) < 10^346 := by
  obtain ⟨W,u,v,hlt,_,hu,hv,he,hw,_,hb,hd,hd',ht⟩ := prepare61 hp hq e hc
  by_cases h : B0 ≤ u
  · have hv' : v ∈ P ∪ Q := by rw [he]; simp
    have hdw := hd' ((by decide : 10^6 ≤ B0).trans h)
    rcases mem_union.mp hv' with hvp | hvq
    · exact one_side certs hp hq e hc hu hv hlt he hw h hb hdw hvp
    · rw [union_comm]
      exact one_side certs hq hp (by rw [mul_comm,e]) (by rw [union_comm,hc]) hu hv hlt
        (by rw [union_comm,he]) hw h hb hdw hvq
  · rcases ht with ht | ht
    · exact ht.trans (by decide +kernel)
    · have h1 := ht.trans (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left
        (Nat.mul_le_mul hd (le_of_not_ge h)) 2))
      unfold B0 at h1
      omega

end E307.CF
#print axioms E307.CF.height_of_certificates
