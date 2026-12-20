import RootCount
open Finset
namespace E307.PS.Gate

variable {x y : Bag × Bag} {A B C P Q S : Bag} {p q d H T J : ℕ} {F : Finset (Bag × Bag)}

variable {n a b u v r s L X g y₀ z₀ : ℕ} {i j : ℤ}

/-!
Two distinct square values amongst all integer shifts up to L.  No lower
cutoff on the shifts is needed.  Zero is a permitted square value.
-/
def TwoShifts (L n : ℕ) : Prop :=
  Squarefree n ∧ ∃ c d : ℤ, d < c ∧ c ≤ L ∧ ∃ y z : ℕ,
    (δ n:ℤ)+c*n=(y:ℤ)^2 ∧ (δ n:ℤ)+d*n=(z:ℤ)^2

def Both (n : ℕ) : Prop :=
  Squarefree n ∧ ∃ y z : ℕ, δ n+2*n=y^2 ∧ δ n=2*n+z^2

theorem shifts_repeat (hx : n ≤ 2^L) (h : TwoShifts L n) : Repeated L n := by
  obtain ⟨hn,c,d,hc,hl,y,z,hy,hz⟩ := h
  have hp : (0:ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn.ne_zero
  have ht : (z:ℤ)^2 < (y:ℤ)^2 := by linarith [mul_lt_mul_of_pos_right hc hp]
  have hzy : z < y := by
    by_contra! hh
    exact ht.not_ge (by exact_mod_cast Nat.pow_le_pow_left hh 2)
  refine ⟨hn,y,z,hzy,?_,?_,⟨c,by linarith⟩⟩
  · have hh : (δ n:ℤ) ≤ (L:ℤ)*n := by exact_mod_cast small_delta hn hx
    have he : (y:ℤ)^2 ≤ 2*(L:ℤ)*n := by linarith [mul_le_mul_of_nonneg_right hl hp.le]
    exact_mod_cast he
  · apply Int.natCast_dvd_natCast.mp
    refine ⟨c-d,?_⟩
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hzy.le]
    linarith

theorem both_shifts (hl : 2 ≤ L) (hn : Both n) : TwoShifts L n := by
  obtain ⟨ha,y,z,hy,hz⟩ := hn
  refine ⟨ha,2,-2,by decide,by omega,y,z,by exact_mod_cast hy,?_⟩
  rw [hz];push_cast;ring

theorem sf_prod (ha : Primes A) : Squarefree (D A) := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hh
  have he := Nat.mem_primeFactors.mpr ⟨hp,dvd_trans (dvd_mul_right _ _) hh,(posD ha).ne'⟩
  rw [show (D A).primeFactors = A from Nat.primeFactors_prod ha] at he
  rw [←splitD he,mul_comm (D _)] at hh
  have hm := (Nat.mul_dvd_mul_iff_left hp.pos).mp hh
  have hf := ha.sub (erase_subset p A)
  have hg := Nat.mem_primeFactors.mpr ⟨hp,hm,(posD hf).ne'⟩
  rw [show (D (A.erase p)).primeFactors = A.erase p from Nat.primeFactors_prod hf] at hg
  exact notMem_erase _ _ hg

/-- The actual prime equation forces the two particular shifts. -/
theorem cycle_both (hp : Primes P) (hq : Primes Q) (he : mass P * mass Q = 1) :
    Both (D P*D Q) := by
  have hs : Squarefree (D P*D Q) := by
    rw [show D P*D Q=D (P ∪ Q) from (prod_union (separated hp hq he)).symm]
    exact sf_prod fun i hi => (mem_union.mp hi).elim (hp i) (hq i)
  have h₁ : δ (D P) = D Q := by
    rw [δ,show (D P).primeFactors=P from Nat.primeFactors_prod hp]
    exact (exchange hp hq he).symm
  have h₂ : δ (D Q) = D P := by
    rw [δ,show (D Q).primeFactors=Q from Nat.primeFactors_prod hq]
    exact (exchange hq hp ((mul_comm _ _).trans he)).symm
  refine ⟨hs,D P+D Q,((D P:ℤ)-D Q).natAbs,?_,?_⟩
  · rw [derivative_product hs,h₁,h₂];ring
  · rw [derivative_product hs,h₁,h₂]
    apply Int.ofNat_inj.mp
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_pow,Int.natCast_natAbs,sq_abs]
    push_cast;ring

def bits (X : ℕ) := Nat.log 2 X+2

noncomputable def hits (X : ℕ) : Finset ℕ := by
  classical
  exact (range (X+1)).filter (TwoShifts (bits X))

noncomputable def bothHits (X : ℕ) : Finset ℕ := by
  classical
  exact (range (X+1)).filter Both

theorem mem_hits : n ∈ hits X ↔ n ≤ X ∧ TwoShifts (bits X) n := by
  classical
  simp only [hits,mem_filter,mem_range,Nat.lt_succ_iff]

theorem mem_both : n ∈ bothHits X ↔ n ≤ X ∧ Both n := by
  classical
  simp only [bothHits,mem_filter,mem_range,Nat.lt_succ_iff]

theorem all_shifts (hx : 0 < X) :
    (hits X).card^96 ≤ (2^143*(bits X)^13)^96 * X^47 := by
  have h : X ≤ 2^(bits X) := by
    apply (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).le.trans
    exact Nat.pow_le_pow_right (by decide) (by unfold bits;omega)
  apply repeat_bound hx (by unfold bits;omega) h
  intro n hn
  obtain ⟨hh,he⟩ := mem_hits.mp hn
  exact ⟨shifts_repeat (hh.trans h) he,hh⟩

theorem both_count (hx : 0 < X) :
    (bothHits X).card^96 ≤ (2^143*(bits X)^13)^96 * X^47 := by
  have hs : bothHits X ⊆ hits X := by
    intro n hn
    obtain ⟨h,h'⟩ := mem_both.mp hn
    exact mem_hits.mpr ⟨h,both_shifts (by unfold bits;omega) h'⟩
  exact (Nat.pow_le_pow_left (card_le_card hs) _).trans (all_shifts hx)

#print axioms mem_hits
#print axioms mem_both
#print axioms cycle_both
#print axioms shifts_repeat
#print axioms all_shifts
#print axioms both_count

end E307.PS.Gate

