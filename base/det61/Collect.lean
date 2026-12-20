import Coverage
import LocalGap

namespace E307.Det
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

def All := Pass (suffix 0) 59 0 1

theorem certificates (certs : All) {W : Bag} (hw : Primes W) (hc : W.card = 59)
    (hs : 2-2/(B0 : ℚ) ≤ mass W) :
    ∃ e, packet (D W) (N W) e = true := by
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
  rw [zero_add,one_mul] at ht
  have hz : 0 < Z := by decide +kernel
  have hD : D W*m=N W*Z := by
    have hh : (D W : ℚ)*m=(N W : ℚ)*Z := by
      rw [← hm, ← ratio hw]; ring
    exact_mod_cast hh
  change enough m → ∃ e : ℕ, packet (D W) (D W*m/Z) e = true at ht
  rw [hD, Nat.mul_div_cancel _ hz] at ht
  exact ht hgoal

theorem minimum {W : Bag} (hw : Primes W) (hc : W.card = 59) :
    limit*B0 ≤ D W := by
  let V := W \ pool 2 23
  have hv : 51 ≤ V.card := by
    have h : (pool 2 23).card = 8 := by decide +kernel
    have hi := card_le_card (inter_subset_right : W ∩ pool 2 23 ⊆ pool 2 23)
    have hj := card_sdiff_add_card_inter W (pool 2 23)
    unfold V
    omega
  have hlow : ∀ p ∈ V, 23 ≤ p := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
    by_contra! h
    exact h2 (covers (hw _ h1) (hw _ h1).two_le h)
  calc
    _ ≤ 23^51 := by decide +kernel
    _ ≤ 23^V.card := Nat.pow_le_pow_right (by decide) hv
    _ ≤ D V := V.pow_card_le_prod (fun p => p) 23 hlow
    _ ≤ D W := Nat.le_of_dvd (posD hw) (dvd_of_sub sdiff_subset)

lemma gap_mass {W : Bag} (hw : Primes W) (hc : W.card = 59)
    {K t : ℕ} (hK : K ≤ limit) (he : t*t + 4*D W*D W = N W*N W + 4*D W*K) :
    2-2/(B0 : ℚ) ≤ mass W := by
  have h : K*B0 ≤ D W := (Nat.mul_le_mul_right B0 hK).trans (minimum hw hc)
  have h₀ : K ≤ D W := by
    exact le_trans (by simpa using Nat.mul_le_mul_left K (by decide : 1 ≤ B0)) h
  have h₁ : 2*(D W-K) ≤ N W := by
    have hx := Nat.sub_add_cancel h₀
    apply root_mono
    nlinarith only [he,Nat.zero_le (t*t),congrArg (fun z => 4*(D W)*z) hx,
      Nat.mul_le_mul_right (D W-K) (Nat.sub_le (D W) K)]
  have h₂ : 2*D W ≤ N W + 2*K := by omega
  have h₃ : (2*B0-2)*D W ≤ N W*B0 := by
    rw [Nat.sub_mul, Nat.sub_le_iff_le_add]
    have ha := Nat.mul_le_mul_right B0 h₂
    nlinarith only [h,ha]
  have hq : ((2*B0-2 : ℕ) : ℚ)*D W ≤ (N W : ℚ)*B0 := by exact_mod_cast h₃
  rw [Nat.cast_sub (by decide : 2 ≤ 2*B0), ← ratio hw] at hq
  push_cast at hq
  have hb : 0 < (B0 : ℚ) := by exact_mod_cast (by decide : 0 < B0)
  apply (mul_le_mul_iff_right₀ (posD' hw)).mp
  apply (mul_le_mul_iff_left₀ hb).mp
  rw [mul_assoc,sub_mul,div_mul_cancel₀ _ hb.ne']
  linarith only [hq]

end E307.Det

