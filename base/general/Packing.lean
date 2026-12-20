import Window

open Finset
namespace E307.Shift
variable {A B S T : Bag} {a b d p n m K J u c : ℕ} {w : ℕ → ℕ}
variable {z : ℤ} {X L H : ℕ}


/-- Positive, nontrivial solutions of n' = n + z, where n' denotes the
    arithmetic derivative, not differentiation of a real variable. -/
def Line (z : ℤ) (n : ℕ) := n ≠ 0 ∧ regular n ∧ (arith n : ℤ) - n = z

def Tag (u d n : ℕ) := ∃ T ⊆ n.primeFactors, D T = d ∧ (d < u → T = n.primeFactors)

theorem line_tag (h : Line z n) (hJ : 0 < J)
    (hω : (∑ p ∈ n.primeFactors, n.factorization p) ≤ J) (u : ℕ) :
    ∃ d : ℕ, 0 < d ∧ d ≤ max (2*J*u) (2*z.natAbs) ∧ Tag u d n := by
  have hg := good_exp h.1 h.2.1
  by_cases hu : u ≤ D n.primeFactors
  · obtain ⟨K,hK,hd,hw⟩ := normalized h.1 h.2.1
    have hc : z.natAbs =
        K * ((W n.factorization n.primeFactors : ℤ) - (D n.primeFactors : ℤ)).natAbs := by
      have hx : z = (K:ℤ) * ((W n.factorization n.primeFactors : ℤ) - (D n.primeFactors : ℤ)) := by
        rw [← h.2.2,hw,Nat.cast_mul,mul_sub]
        congr 1
        exact_mod_cast hd
      rw [hx, Int.natAbs_mul, Int.natAbs_natCast]
    have he : ((W n.factorization n.primeFactors : ℤ) - (D n.primeFactors : ℤ)).natAbs ≤
        z.natAbs := hc.symm ▸ Nat.le_mul_of_pos_left _ hK
    obtain ⟨T,hT,hl,hr⟩ := window (c := z.natAbs) hg hJ hω (by omega) (by omega) hu
    exact ⟨D T, posD (hg.1.sub hT),hr,T,hT,rfl,fun hlt => False.elim (by omega)⟩
  · have ht : u ≤ 2*J*u := Nat.le_mul_of_pos_left _ (by omega)
    exact ⟨_,posD hg.1,le_max_of_le_left ((le_of_not_ge hu).trans ht),_,Subset.rfl,rfl,
      fun _ => rfl⟩

theorem good_shift (h : Line z n) (hz : z ≠ 0) : Good (weight z) n.primeFactors := by
  have hg := good_exp h.1 h.2.1
  refine ⟨hg.1,fun p hp => ?_⟩
  rw [← weight_forced h.1 h.2.1 hz h.2.2 hp]
  exact hg.2 p hp

theorem pack_mod (h : Line z n) (hz : z ≠ 0) (ht : T ⊆ n.primeFactors) :
    ∃ v : ℕ, n = D T * v ∧ arith n ≡ W (weight z) T * v [MOD D T] := by
  obtain ⟨K,hK,hd,hw⟩ := normalized h.1 h.2.1
  have he : W n.factorization n.primeFactors = W (weight z) n.primeFactors := by
    unfold W
    exact sum_congr rfl (fun p hp => by rw [weight_forced h.1 h.2.1 hz h.2.2 hp])
  refine ⟨K*D (n.primeFactors \ T),?_,?_⟩
  · calc
      _ = K*D n.primeFactors := hd
      _ = _ := by rw [d_sdiff ht]; ring
  · rw [hw,he,w_split _ ht]
    calc
      _ = D T * (K * W (weight z) (n.primeFactors \ T)) +
          W (weight z) T * (K * D (n.primeFactors \ T)) := by ring
      _ ≡ _ [MOD D T] := Nat.ModEq.modulus_mul_add

/-- r is the product of any shared subcollection of prime bases, including
    bases occurring to higher powers in the numbers being counted. -/
theorem spacing (hn : Line z n) (hm : Line z m) (hz : z ≠ 0)
    (ht : T ⊆ n.primeFactors) (hs : T ⊆ m.primeFactors) :
    n ≡ m [MOD (D T)^2] := by
  obtain ⟨a,ha,hn'⟩ := pack_mod hn hz ht
  obtain ⟨b,hb,hm'⟩ := pack_mod hm hz hs
  have he : n + arith m = m + arith n := by have := hn.2.2; have := hm.2.2; omega
  have hnm : n ≡ m [MOD D T] := by
    rw [ha,hb]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ a)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ b)).symm
  have hx : arith m ≡ arith n [MOD D T] :=
    Nat.ModEq.add_left_cancel hnm (congrArg (fun v => v % D T) he)
  have hy := Nat.ModEq.cancel_left_of_coprime ((good_shift hn hz).sub ht).unit
    (hn'.symm.trans (hx.symm.trans hm'))
  rw [ha,hb,sq]
  exact hy.mul_left' _

theorem recover_set (ha : Primes A) (hb : Primes B) (he : D A = D B) : A = B := by
  rw [← Nat.primeFactors_prod ha, ← Nat.primeFactors_prod hb]
  exact congrArg Nat.primeFactors he

theorem same_tag (hn : Line z n) (hm : Line z m) (hz : z ≠ 0)
    (ht : Tag u d n) (hs : Tag u d m) :
    (d < u → n = m) ∧ n ≡ m [MOD d^2] := by
  obtain ⟨A,hA,hA',ha⟩ := ht
  obtain ⟨B,hB,hB',hb⟩ := hs
  have he := recover_set ((good_shift hn hz).1.sub hA) ((good_shift hm hz).1.sub hB)
    (hA'.trans hB'.symm)
  subst B
  refine ⟨?_, hA' ▸ spacing hn hm hz hA hB⟩
  intro hlt
  have hn' : n = ∏ p ∈ A, p ^ weight z p := by
    rw [ha hlt]
    exact (fact_prod hn.1).symm.trans (prod_congr rfl
      (fun p hp => by rw [weight_forced hn.1 hn.2.1 hz hn.2.2 hp]))
  have hm' : m = ∏ p ∈ A, p ^ weight z p := by
    rw [hb hlt]
    exact (fact_prod hm.1).symm.trans (prod_congr rfl
      (fun p hp => by rw [weight_forced hm.1 hm.2.1 hz hm.2.2 hp]))
  exact hn'.trans hm'.symm

#print axioms same_tag
end E307.Shift

