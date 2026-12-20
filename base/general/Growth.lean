import Blocks

open Finset
open scoped NumberTheorySymbols
namespace E307.Splice
variable {A B : Bag} {q m d a b h : ℕ}


/-- Integer AM–GM by replacing a pair on either side of the mean. -/
theorem smooth (S : Bag) (f : ℕ → ℕ) (t : ℕ)
    (h : (∑ i ∈ S, f i) ≤ S.card*t) : (∏ i ∈ S, f i) ≤ t^S.card := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    by_cases h₁ : ∀ i ∈ S, f i ≤ t
    · rw [← prod_const]
      exact prod_le_prod (fun _ _ => Nat.zero_le _) h₁
    push Not at h₁
    obtain ⟨i,hi,hi'⟩ := h₁
    have h₂ : ∃ j ∈ S, f j < t := by
      by_contra! hle
      have hh : (∑ _ ∈ S, t) < ∑ j ∈ S, f j := sum_lt_sum hle ⟨i,hi,hi'⟩
      simp only [sum_const,smul_eq_mul] at hh
      omega
    obtain ⟨j,hj,hj'⟩ := h₂
    have hji : j ∈ S.erase i := mem_erase.mpr ⟨by rintro rfl; omega, hj⟩
    let g (x : ℕ) := if x = j then f i + f j - t else f x
    have hg : g j = f i + f j - t := by simp [g]
    have heq : ∀ x ∈ (S.erase i).erase j, g x = f x :=
      fun x hx => if_neg (mem_erase.mp hx).1
    have hcard := card_erase_add_one hi
    have hg' : (∑ x ∈ S.erase i, g x) ≤ (S.erase i).card*t := by
      rw [← add_sum_erase _ _ hji, hg, sum_congr rfl heq]
      rw [← add_sum_erase _ _ hi, ← add_sum_erase _ _ hji, ← hcard, add_mul, one_mul] at h
      have hrest : (∑ x ∈ (S.erase i).erase j, f x) =
          ((S.erase i).erase j).sum f := rfl
      omega
    have ih' := Nat.mul_le_mul_left t (ih _ (erase_ssubset hi) g hg')
    rw [← mul_prod_erase _ _ hji,hg,prod_congr rfl heq,← pow_succ',hcard] at ih'
    have hxy : f i * f j ≤ t * (f i + f j - t) := by
      have e : f i + f j - t + t = f i + f j := by omega
      nlinarith only [congrArg (t * ·) e, hi', hj']
    rw [← mul_prod_erase _ _ hi, ← mul_prod_erase _ _ hji, ← mul_assoc]
    rw [← mul_assoc] at ih'
    exact le_trans (Nat.mul_le_mul_right _ hxy) ih'

theorem product_mean (hB : Primes B) (hk : 0 < B.card) :
    B.card^B.card * D B^(B.card-1) ≤ (N B)^B.card := by
  have hh := smooth B (fun p => B.card * D (B.erase p)) (N B)
    (by rw [← Finset.mul_sum]; exact le_rfl)
  apply Nat.le_of_mul_le_mul_right _ (posD hB)
  calc
    _ = (B.card * D B)^B.card := by
      rw [mul_pow, mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
    _ = ∏ p ∈ B, (B.card * D (B.erase p)) * p := by
      rw [← Finset.prod_const (s := B) (B.card * D B)]
      exact prod_congr rfl (fun p hp => by rw [mul_assoc,splitD hp])
    _ ≤ _ := by rw [prod_mul_distrib]; exact Nat.mul_le_mul_right (D B) hh

theorem big_derivative (hB : Primes B) (hk : 2 ≤ B.card) (hs : m * N B < D B) :
    B.card^B.card * m^(B.card-1) < N B := by
  have h₁ := product_mean hB (by omega)
  have h₂ := Nat.pow_lt_pow_left hs (show B.card-1 ≠ 0 by omega)
  apply Nat.lt_of_mul_lt_mul_right (a := (N B)^(B.card-1))
  rw [mul_assoc, ← mul_pow, ← pow_succ', Nat.sub_add_cancel (show 1 ≤ B.card by omega)]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h₂ (by positivity)) h₁

theorem exp_mono {l k : ℕ} (hl : 0 < l) (h : l ≤ k) (hm : 0 < m) :
    l^l * m^(l-1) ≤ k^k * m^(k-1) :=
  Nat.mul_le_mul (le_trans (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_right (by omega) h))
    (Nat.pow_le_pow_right hm (Nat.sub_le_sub_right h _))

/-- The second alternative does not permit a single prime for the plus block. -/
theorem not_one (hB : Primes B) (hm : 0 < m) (hv : D B = (q+2)*m+2)
    (hn : N B + D B = q*(m+1)) : B.card ≠ 1 := by
  intro h
  obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp h
  simp [N,D] at hv hn
  have hq : q = 2*m+3 := by nlinarith only [hv,hn]
  have hr : r = (2*m+1)*(m+2) := by rw [hv,hq]; ring
  exact Nat.not_prime_of_mul_eq hr.symm (by omega) (by omega) (hB r (mem_singleton_self _))

theorem case_two_growth (hB : Primes B) (hq : q % 2 = 1) (hm : m % 2 = 1)
    (hv : D B = (q+2)*m+2) (hn : N B + D B = q*(m+1)) :
    (q % 4 = 1 ∧ B.card % 8 = 1 ∧ 9 ≤ B.card ∧ 9^9*m^8 + 2*m+2 < q)
    ∨ (q % 4 = 3 ∧ B.card % 8 = 7 ∧ 7 ≤ B.card ∧ 7^7*m^6 + 2*m+2 < q) := by
  have he : (B.card : R) = eps q := by
    have hh := countB (e := 1) hB hq hm hv (by simpa using hn)
    simpa using hh
  have hc : B.card % 8 = (eps q).val := by rw [← he,ZMod.val_natCast]
  have hs : m*N B < D B := by
    have e : D B = m*N B + 2*(m+1)^2 := by
      have he' : N B + 2*m+2 = q := by nlinarith only [hn,hv]
      rw [hv,← he']; ring
    rw [e]; exact Nat.lt_add_of_pos_right (by positivity)
  have hx : N B + 2*m+2 = q := by nlinarith only [hn,hv]
  have hno := not_one hB (by omega) hv hn
  have hgt (l : ℕ) (hl : 2 ≤ l) (hl' : l ≤ B.card) :
      l^l*m^(l-1) + 2*m+2 < q := by
    have hh := lt_of_le_of_lt (exp_mono (by omega) hl' (show 0 < m by omega))
      (big_derivative hB (by omega) hs)
    omega
  rcases Nat.odd_mod_four_iff.mp hq with h | h
  · rw [eps,if_pos h,show (1:R).val=1 by decide] at hc
    exact Or.inl ⟨h,hc,by omega,hgt 9 (by decide) (by omega)⟩
  · rw [eps,if_neg (by omega),show (-1:R).val=7 by decide] at hc
    exact Or.inr ⟨h,hc,by omega,hgt 7 (by decide) (by omega)⟩

#print axioms case_two_growth
end E307.Splice

