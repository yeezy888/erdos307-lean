import PrimeMass

/-! A prime-covering list, a rational sum evaluator, and the exchange inequality.
    Only coverage of the primes is used. The sieve itself need not be complete. -/

namespace E307
open Finset

def screen (n : ℕ) : Bool :=
  [2,3,5,7,11,13,17,19,23,29,31,37].all (fun d => decide (d = n) || n % d != 0)

def candidates (lo hi : ℕ) : List ℕ :=
  (List.range hi).filter fun n => decide (lo ≤ n) && screen n

def pool (lo hi : ℕ) : Bag := (candidates lo hi).toFinset

theorem fits {p lo hi : ℕ} (h : p ∈ pool lo hi) : lo ≤ p ∧ p < hi := by
  simp only [pool, List.mem_toFinset, candidates, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.2.1, h.1⟩

theorem covers {p lo hi : ℕ} (hp : Nat.Prime p) (hl : lo ≤ p) (hu : p < hi) :
    p ∈ pool lo hi := by
  simp only [pool, List.mem_toFinset, candidates, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hu, hl, ?_⟩
  unfold screen
  apply List.all_eq_true.mpr
  intro d hd
  by_cases he : d = p
  · simp [he]
  have h1 : d ≠ 1 := by
    intro h
    subst d
    simp at hd
  have h0 : p % d ≠ 0 := fun h =>
    ((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)).elim h1 he
  simp [h0]

def tally : List ℕ → ℕ × ℕ
  | [] => (1, 0)
  | p :: l => let r := tally l; (p * r.1, r.1 + p * r.2)

theorem tally_sound (l : List ℕ) (hn : l.Nodup) (hp : ∀ i ∈ l, 0 < i) :
    D l.toFinset = (tally l).1 ∧
    ((tally l).1 : ℚ) * mass l.toFinset = (tally l).2 := by
  induction l with
  | nil => simp [tally, D, mass]
  | cons p l ih =>
    obtain ⟨hne, ht⟩ := List.nodup_cons.mp hn
    have h0 : (0 : ℚ) < p := by exact_mod_cast hp p (by simp)
    obtain ⟨hd, hn'⟩ := ih ht (fun i hi => hp i (by simp [hi]))
    have hpm : p ∉ l.toFinset := by simpa using hne
    change D (p :: l).toFinset = p * (tally l).1 ∧
      ((p * (tally l).1 : ℕ) : ℚ) * mass (p :: l).toFinset =
      (((tally l).1 + p * (tally l).2 : ℕ) : ℚ)
    rw [List.toFinset_cons]
    constructor
    · unfold D at hd ⊢
      rw [prod_insert hpm, hd]
    · unfold mass at hn' ⊢
      rw [sum_insert hpm]
      push_cast
      rw [← hn']
      field_simp

theorem pool_sound {lo hi k d n : ℕ} (hl : 0 < lo)
    (check : ((candidates lo hi).length, tally (candidates lo hi)) = (k,d,n)) :
    (pool lo hi).card = k ∧ D (pool lo hi) = d ∧ (d : ℚ) * mass (pool lo hi) = n := by
  have hn : (candidates lo hi).Nodup := List.nodup_range.filter _
  have hp : ∀ i ∈ candidates lo hi, 0 < i := by
    intro i hi'
    exact hl.trans_le (fits (lo := lo) (hi := hi) (List.mem_toFinset.mpr hi')).1
  obtain ⟨hc, ht⟩ := Prod.mk.inj check
  obtain ⟨hd, hm⟩ := tally_sound _ hn hp
  rw [ht] at hd hm
  exact ⟨(List.toFinset_card_of_nodup hn).trans hc, hd, hm⟩

theorem cut {lo hi : ℕ} (hlo : 0 < lo) (hhi : 0 < hi)
    {A : Bag} (ha : Primes A) (hal : ∀ p ∈ A, lo ≤ p) :
    mass A ≤ mass (pool lo hi) +
      ((A.card : ℚ) - (pool lo hi).card) * (1 / (hi : ℚ)) := by
  let R := pool lo hi
  have hhi' : (0 : ℚ) < hi := by exact_mod_cast hhi
  have hL : mass (A \ R) ≤ ((A \ R).card : ℚ) * (1 / (hi : ℚ)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hp
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hp
    have he : hi ≤ p := le_of_not_gt (fun h => hn (covers (ha p hm) (hal p hm) h))
    exact one_div_le_one_div_of_le hhi' (by exact_mod_cast he)
  have hR : ((R \ A).card : ℚ) * (1 / (hi : ℚ)) ≤ mass (R \ A) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hp
    obtain ⟨he, ht⟩ := fits (mem_sdiff.mp hp).1
    exact one_div_le_one_div_of_le (by exact_mod_cast hlo.trans_le he)
      (by exact_mod_cast ht.le)
  have c1 : ((A \ R).card : ℚ) + (A ∩ R).card = A.card := by
    exact_mod_cast card_sdiff_add_card_inter A R
  have c2 : ((R \ A).card : ℚ) + (R ∩ A).card = R.card := by
    exact_mod_cast card_sdiff_add_card_inter R A
  have s2 := partsMass R A
  rw [inter_comm R A] at c2 s2
  change mass A ≤ mass R + ((A.card : ℚ) - R.card) * (1 / (hi : ℚ))
  rw [← c1, ← c2]
  linarith only [hL, hR, partsMass A R, s2]

theorem tail {A : Bag} {b : ℕ} (hb : 0 < b) (h : ∀ p ∈ A, b ≤ p) :
    mass A ≤ (A.card : ℚ) * (1 / (b : ℚ)) := by
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro p hp
  exact one_div_le_one_div_of_le (by exact_mod_cast hb) (by exact_mod_cast h p hp)

end E307
