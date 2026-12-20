import PrimeMass
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.Intervals

open Finset
namespace E307.Shift
variable {A B S T : Bag} {a b d p n m K J u c : ℕ} {w : ℕ → ℕ}

/-! Weighted cofactor sums. The coefficients in an arithmetic derivative
are the exponents of the corresponding primes. -/

def W (w : ℕ → ℕ) (S : Bag) := ∑ p ∈ S, w p * D (S.erase p)
def Good (w : ℕ → ℕ) (S : Bag) := Primes S ∧ ∀ p ∈ S, 0 < w p ∧ w p < p

theorem Good.sub (h : Good w S) (ht : T ⊆ S) : Good w T :=
  ⟨h.1.sub ht,fun p hp => h.2 p (ht hp)⟩

theorem Good.unit (h : Good w S) : (D S).Coprime (W w S) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  have hf : p.Coprime (w p) :=
    (h.1 p hp).coprime_iff_not_dvd.mpr
      fun hh => (Nat.not_le.mpr (h.2 p hp).2) (Nat.le_of_dvd (h.2 p hp).1 hh)
  have he : p.Coprime (D (S.erase p)) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    obtain ⟨hne,hm⟩ := mem_erase.mp hr
    exact (Nat.coprime_primes (h.1 p hp) (h.1 r hm)).mpr hne.symm
  have hz : p ∣ ∑ r ∈ S.erase p, w r * D (S.erase r) := by
    apply Finset.dvd_sum
    intro r hr
    exact dvd_mul_of_dvd_right (dvdD (mem_erase.mpr ⟨(mem_erase.mp hr).1.symm,hp⟩)) _
  apply (h.1 p hp).coprime_iff_not_dvd.mpr
  unfold W
  rw [← S.sum_erase_add (fun r => w r * D (S.erase r)) hp, Nat.dvd_add_right hz]
  exact (h.1 p hp).coprime_iff_not_dvd.mp (hf.mul_right he)

theorem Good.neq (h : Good w S) : W w S ≠ D S := by
  intro he
  have h1 := h.unit
  rw [he] at h1
  rcases S.eq_empty_or_nonempty with h0 | ⟨p,hp⟩
  · simp [h0,D,W] at he
  · have hh := Nat.le_of_dvd (posD h.1) (dvdD hp)
    have hl := (h.1 p hp).two_le
    have ht := h1.gcd_eq_one
    rw [Nat.gcd_self] at ht
    omega

theorem d_sdiff (ht : T ⊆ S) : D S = D T * D (S \ T) := by
  exact (mul_comm _ _ |>.trans (Finset.prod_sdiff ht (f := fun i => i))).symm

theorem w_split (w : ℕ → ℕ) (ht : T ⊆ S) :
    W w S = W w T * D (S \ T) + D T * W w (S \ T) := by
  unfold W
  rw [← sum_sdiff ht, add_comm, sum_mul, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro p hp
    have h₁ : T.erase p ⊆ S.erase p := erase_subset_erase _ ht
    have h₂ : S.erase p \ T.erase p = S \ T := by
      ext i
      simp only [mem_sdiff,mem_erase]
      by_cases hi : i = p
      · subst i; simp [hp]
      · simp [hi]
    rw [d_sdiff h₁,h₂,mul_assoc]
  · apply sum_congr rfl
    intro p hp
    have h₁ : T ⊆ S.erase p := by
      intro i hi
      exact mem_erase.mpr ⟨by rintro rfl; exact (mem_sdiff.mp hp).2 hi,ht hi⟩
    have h₂ : S.erase p \ T = (S \ T).erase p := by
      ext i
      simp [and_assoc]
    rw [d_sdiff h₁,h₂,mul_left_comm]

def arith (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n.factorization p * (n/p)
def regular (n : ℕ) := ∀ p ∈ n.primeFactors, n.factorization p < p
def weight (z : ℤ) (p : ℕ) := z.natAbs.factorization p + 1

theorem fact_prod (hn : n ≠ 0) : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
  rw [← Nat.prod_factorization_eq_prod_primeFactors (fun p e => p ^ e)]
  exact Nat.prod_factorization_pow_eq_self hn

theorem exp_budget (hn : n ≠ 0) (hb : n ≤ m) :
    ∑ p ∈ n.primeFactors, n.factorization p ≤ Nat.log 2 m := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [← Finset.prod_pow_eq_pow_sum]
  apply le_trans _ hb
  refine le_trans ?_ (fact_prod hn).le
  exact prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp =>
    Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _

theorem good_exp (hn : n ≠ 0) (hr : regular n) : Good n.factorization n.primeFactors :=
  ⟨fun _ hp => Nat.prime_of_mem_primeFactors hp, fun p hp =>
    ⟨(Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
      (Nat.dvd_of_mem_primeFactors hp),hr p hp⟩⟩

theorem normalized (hn : n ≠ 0) (hr : regular n) :
    ∃ K : ℕ, 0 < K ∧ n = K * D n.primeFactors ∧
    arith n = K * W n.factorization n.primeFactors := by
  obtain ⟨K,hK⟩ := Nat.prod_primeFactors_dvd n
  have he : n = K * D n.primeFactors := by rw [mul_comm]; exact hK
  have hpos : 0 < K := Nat.pos_of_ne_zero (fun h => hn (by simpa [h] using he))
  refine ⟨K,hpos,he,?_⟩
  unfold arith W
  rw [Finset.mul_sum]
  refine sum_congr rfl (fun p hp => ?_)
  have hh : n / p = K * D (n.primeFactors.erase p) := by
    apply Nat.eq_of_mul_eq_mul_right ((good_exp hn hr).1 p hp).pos
    rw [Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp),mul_assoc,splitD hp,← he]
  rw [hh, mul_left_comm]

theorem gap_unit (h : Good w S) :
    ((W w S : ℤ) - (D S : ℤ)).natAbs.Coprime (D S) := by
  rcases le_total (D S) (W w S) with ha | ha
  · rw [show ((W w S:ℤ) - D S).natAbs = W w S - D S by omega]
    exact ((Nat.coprime_sub_self_right ha).mpr h.unit).symm
  · rw [show ((W w S:ℤ) - D S).natAbs = D S - W w S by omega]
    exact ((Nat.coprime_self_sub_right ha).mpr h.unit).symm

/-- At every prime in the support, the shift fixes the multiplicity.
    The hypothesis excludes all p^p factors, also when n is not squarefree. -/
theorem weight_forced {z : ℤ} (hn : n ≠ 0) (hr : regular n) (hz : z ≠ 0)
    (he : (arith n : ℤ) - n = z) (hp : p ∈ n.primeFactors) :
    n.factorization p = weight z p := by
  let S := n.primeFactors
  obtain ⟨k,hk,hd,hw⟩ := normalized hn hr
  have hg := good_exp hn hr
  have hdz : z.natAbs = k * ((W n.factorization S : ℤ) - (D S : ℤ)).natAbs := by
    have hx : z = (k : ℤ)*((W n.factorization S : ℤ) - (D S : ℤ)) := by
      rw [← he,hw,Nat.cast_mul,mul_sub]
      exact congrArg (fun r : ℤ => (k:ℤ) * W n.factorization S - r)
        (by exact_mod_cast hd)
    rw [hx,Int.natAbs_mul,Int.natAbs_natCast]
  have hdp : (D S).factorization p = 1 := by
    unfold D
    rw [Nat.factorization_prod_apply (fun r hr' => (hg.1 r hr').ne_zero)]
    rw [sum_eq_single_of_mem _ hp]
    · simp [(hg.1 p hp).factorization]
    · intro r hr' hne
      simp [(hg.1 r hr').factorization,Ne.symm hne]
  have hnz : ((W n.factorization S : ℤ) - (D S : ℤ)).natAbs ≠ 0 := by
    intro hh
    rw [hh, mul_zero, Int.natAbs_eq_zero] at hdz
    contradiction
  have hnd := (hg.1 p hp).coprime_iff_not_dvd.mp
    (Nat.Coprime.of_dvd_left (dvdD hp) (gap_unit hg).symm)
  have hval : (n.factorization p) = k.factorization p + (D S).factorization p := by
    conv => lhs; rw [hd,Nat.factorization_mul hk.ne' (posD hg.1).ne',Finsupp.add_apply]
  unfold weight
  rw [hval,hdp,hdz,Nat.factorization_mul hk.ne' hnz,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]

#print axioms weight_forced
end E307.Shift

