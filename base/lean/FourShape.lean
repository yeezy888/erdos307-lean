import Shape
/-! Structural reduction for the four-prime branch. -/
namespace E307
open Finset
set_option maxHeartbeats 1200000

theorem splitN {P : Bag} (hp : Primes P) {g : ℕ} (hg : g ∈ P) :
    N P = g * N (P.erase g) + D (P.erase g) := by
  have hp' := hp.sub (erase_subset g P)
  have hg' : (0 : ℚ) < g := by exact_mod_cast (hp g hg).pos
  have h : (N P : ℚ) = (g : ℚ) * N (P.erase g) + D (P.erase g) := by
    rw [← ratio hp, ← ratio hp', ← splitMass hg, ← splitD hg, Nat.cast_mul]
    rw [mul_add, mul_assoc _ (g : ℚ) (1 / (g : ℚ)), mul_one_div, div_self hg'.ne', mul_one]
    ring
  exact_mod_cast h

theorem many58 {A : Bag} (ha : Primes A) (hm : 2 ≤ mass A) : 58 ≤ A.card := by
  have h := cut (lo := 2) (hi := 271) (by decide) (by decide) ha (fun p hp => (ha p hp).two_le)
  rw [pool57.1] at h
  push_cast at h
  by_contra! hh
  have hh' : (A.card : ℚ) ≤ 57 := by exact_mod_cast (show A.card ≤ 57 by omega)
  linarith only [h, hh', hm, pool57.2]

theorem small66 {A : Bag} (ha : Primes A) (hc : A.card ≤ 66) : mass A < 20259/10000 := by
  have h := cut (lo := 2) (hi := 331) (by decide) (by decide) ha (fun p hp => (ha p hp).two_le)
  rw [pool66.1] at h
  push_cast at h
  have hh' : (A.card : ℚ) ≤ 66 := by exact_mod_cast hc
  linarith only [h, hh', pool66.2]

theorem max_four {P Q : Bag} (hp : Primes P) (hq : Primes Q) (ht : P.card = 4)
    (e : mass P * mass Q = 1) (hc : (P ∪ Q).card ≤ 67) :
    ∃ g ∈ P, 100000 ≤ g ∧ 85/100 < mass P := by
  have hd := separated hp hq e
  have hu : Primes (P ∪ Q) := fun p h => (mem_union.mp h).elim (hp p) (hq p)
  have hs : mass (P ∪ Q) = mass P + mass Q := sum_union hd
  have he : 2 ≤ mass (P ∪ Q) := by
    rw [hs]
    by_contra! hh
    have h1 := mass_nonneg P
    have h2 := mass_nonneg Q
    have ht' : 0 < (2 - (mass P + mass Q)) * (2 + (mass P + mass Q)) :=
      mul_pos (by linarith) (by linarith)
    linarith only [sq_nonneg (mass P - mass Q), ht', e]
  have hqsize := many58 hu he
  rw [card_union_of_disjoint hd] at hqsize
  obtain ⟨g,hg,hm⟩ := exists_max_image P (fun x => x) (card_pos.mp (by omega))
  have hl : 2^54 ≤ D Q :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 54 ≤ Q.card by omega)).trans
      (Q.pow_card_le_prod (fun p => p) 2 (fun p h => (hq p h).two_le))
  have hbig : 100000 ≤ g := by
    by_contra! hh
    rw [exchange hp hq e] at hl
    have hu' : N P ≤ ∑ _ ∈ P, (100000 : ℕ)^3 := by
      apply Finset.sum_le_sum
      intro p h
      have hpc : (P.erase p).card = 3 := by rw [card_erase_of_mem h, ht]
      rw [← hpc]
      apply Finset.prod_le_pow_card
      intro r hr
      exact le_trans (hm r (mem_erase.mp hr).2) hh.le
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, ht] at hu'
    omega
  have hgin : g ∈ P ∪ Q := mem_union_left _ hg
  have hcut := small66 (hu.sub (erase_subset g (P ∪ Q)))
    (by rw [card_erase_of_mem hgin]; omega)
  have h1 := splitMass hgin
  rw [hs] at h1
  have hg' : 1 / (g : ℚ) ≤ 1/100000 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast hbig)
  refine ⟨g,hg,hbig,?_⟩
  apply reciprocal_gap (r := 2026/1000) e (mass_nonneg P) _ (by norm_num) (by norm_num)
  linarith only [hg',hcut,h1]

theorem triple_shape {A : Bag} (ha : Primes A) (ht : A.card = 3) (hm : 849/1000 < mass A) :
    ∃ r : ℕ, 5 ≤ r ∧ r ≤ 100 ∧ A = {2,3,r} := by
  obtain ⟨a,b,r,hab,hbr,rfl⟩ := order_three ht
  have pa := ha a (by simp)
  have pb := ha b (by simp)
  have pr := ha r (by simp)
  rw [triple_mass hab hbr] at hm
  have h2 : a = 2 := by
    by_contra hh
    have ha2 := pa.two_le
    have h1 : 1/(a : ℚ) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (show 3 ≤ a by omega))
    have h2 : 1/(b : ℚ) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (show 4 ≤ b by omega))
    have h3 : 1/(r : ℚ) ≤ 1/5 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (show 5 ≤ r by omega))
    linarith only [hm,h1,h2,h3]
  subst a
  have ho1 := pb.eq_two_or_odd
  have ho2 := pr.eq_two_or_odd
  have h3 : b = 3 := by
    by_contra hh
    have h2 : 1/(b : ℚ) ≤ 1/5 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (show 5 ≤ b by omega))
    have h3 : 1/(r : ℚ) ≤ 1/7 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (show 7 ≤ r by omega))
    push_cast at hm
    linarith only [hm,h2,h3]
  subst b
  refine ⟨r,by omega,?_,rfl⟩
  by_contra! hh
  have h1 : 1/(r : ℚ) ≤ 1/100 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast hh.le)
  push_cast at hm
  linarith only [hm,h1]

/-- For an auxiliary prime f dividing 5r+6, adjoining r and f to Q
    forces a nearly maximal sum. The square is centered at 1/2 of
    (1.18923 + 2/3). The argument is uniform in r. -/
theorem auxiliary_mass {r f : ℕ} (hr : 5 ≤ r) (hf : 0 < f) (hd : f ≤ 5*r+6)
    {t y : ℚ} (ht : 0 ≤ t) (ht' : t ≤ 1/100000) (hy : 0 ≤ y)
    (e : (5/6 + 1/(r : ℚ) + t) * y = 1) :
    118923/100000 ≤ 1/(r : ℚ) + 1/(f : ℚ) + y := by
  let s : ℚ := 5/6 + 1/(r : ℚ)
  have hr' : (0 : ℚ) < r := by exact_mod_cast (show 0 < r by omega)
  have hf' : (0 : ℚ) < f := by exact_mod_cast hf
  have hs : 5/6 ≤ s := le_add_of_nonneg_right (by positivity)
  have hs' : 0 < s := by linarith
  have h1 : 1/(5*(r : ℚ)+6) ≤ 1/(f : ℚ) :=
    one_div_le_one_div_of_le hf' (by exact_mod_cast hd)
  have h2 : s*(1/(5*(r : ℚ)+6)) = (s-5/6)/6 := by
    unfold s
    field_simp
    ring
  change (s + t)*y = 1 at e
  have hy' : y ≤ 6/5 := by
    have := mul_le_mul_of_nonneg_right (show 5/6 ≤ s+t by linarith) hy
    linarith only [this,e]
  have hh := mul_le_mul ht' hy' hy (by norm_num)
  have h' := mul_le_mul_of_nonneg_left h1 hs'.le
  have h3 : 1/(r : ℚ) = s - 5/6 := by unfold s; ring
  rw [h3]
  apply (mul_le_mul_iff_right₀ hs').mp
  linarith only [sq_nonneg (s-(118923/100000+2/3)/2), hh, h', h2, e]

end E307
