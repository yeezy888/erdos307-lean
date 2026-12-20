import Block8

open Finset
open scoped NumberTheorySymbols
namespace E307.Splice
variable {A B : Bag} {q m d a b h : ℕ}

/-! The two-block parameterization is due to Yicheng Qiao (Dec 2026).
We derive the two alternatives here directly from the prime-sum equation.
The product splitting lemmas are taken from the local file lean/Divisor.lean. -/

theorem partitionN {Q T : Bag} (hq : Primes Q) (ht : T ⊆ Q) :
    N Q = D (Q \ T) * N T + D T * N (Q \ T) := by
  have h1 := partsD Q T
  have h2 := partsMass Q T
  have h3 : Q ∩ T = T := by
    ext p
    exact ⟨fun h => (mem_inter.mp h).2,fun h => mem_inter.mpr ⟨ht h,h⟩⟩
  rw [h3] at h1 h2
  have h4 : (N Q : ℚ) = D (Q \ T) * (N T : ℚ) + D T * (N (Q \ T) : ℚ) := by
    rw [← ratio hq,← ratio (hq.sub ht),← ratio (hq.sub (sdiff_subset : Q \ T ⊆ Q)),
        ← h1, ← h2, Nat.cast_mul]
    ring
  exact_mod_cast h4

theorem recover_block {Q : Bag} {R C : ℕ} (hq : Primes Q)
    (hRC : Nat.Coprime R C) (he : D Q = R*C) :
    ∃ T : Bag, T ⊆ Q ∧ D T = R ∧ D (Q \ T) = C := by
  let T := Q.filter (fun p => p ∣ R)
  have ht : T ⊆ Q := filter_subset _ _
  have hd : D (Q \ T)*D T = R*C := by
    have h3 : Q ∩ T = T := by
      ext p
      exact ⟨fun h => (mem_inter.mp h).2,fun h => mem_inter.mpr ⟨ht h,h⟩⟩
    rw [← he,← partsD Q T,h3]
  have htC : Nat.Coprime (D T) C := by
    apply Nat.coprime_prod_left_iff.mpr
    exact fun p hp => hRC.coprime_dvd_left (mem_filter.mp hp).2
  have hR : Nat.Coprime R (D (Q \ T)) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hp
    apply Nat.Coprime.symm
    exact (hq p hm).coprime_iff_not_dvd.mpr fun h => hn (mem_filter.mpr ⟨hm,h⟩)
  have hd1 : D T ∣ R := htC.dvd_of_dvd_mul_right (by rw [← hd]; exact dvd_mul_left _ _)
  have hd2 : R ∣ D T := hR.dvd_of_dvd_mul_left (by rw [hd]; exact dvd_mul_right _ _)
  have htR := Nat.dvd_antisymm hd1 hd2
  refine ⟨T,ht,htR,?_⟩
  rw [← htR, mul_comm (D T) C] at hd
  exact Nat.eq_of_mul_eq_mul_right (posD (hq.sub ht)) hd


theorem shift {u v x y : ℕ} (hq : q % 2 = 1) (hm : m % 2 = 1)
    (hu : u + 2 = (q+2)*m) (hv : v = (q+2)*m+2)
    (hc : u.Coprime v)
    (he : x*v+u*y = q*(m-1)*v+u*(q*(m+1))) :
    ∃ e : ℕ, e ≤ 1 ∧ x+q = q*m + e*u ∧ y+e*v = q*(m+1) := by
  have hm1 : q * (m-1) + q = q*m := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have hu1 : u + 2 = q*m + 2*m := by rw [hu]; ring
  have ht : q*(m-1) < u := by omega
  have hx : x % u = q*(m-1) := by
    have h : x*v ≡ q*(m-1)*v [MOD u] := by
      calc
        _ ≡ u*y+x*v [MOD u] := Nat.ModEq.modulus_mul_add.symm
        _ = u*(q*(m+1))+q*(m-1)*v := by rw [add_comm, he, add_comm]
        _ ≡ _ [MOD u] := Nat.ModEq.modulus_mul_add
    exact Eq.trans (Nat.ModEq.cancel_right_of_coprime hc h) (Nat.mod_eq_of_lt ht)
  let e := x/u
  have hx' : x = q*(m-1)+e*u := by
    rw [← hx, mul_comm e, Nat.mod_add_div]
  have hy' : y+e*v = q*(m+1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < u by omega)
    rw [hx'] at he
    nlinarith only [he]
  refine ⟨e, ?_, by omega, hy'⟩
  have hv' : v = q*m + 2*m+2 := by rw [hv]; ring
  by_contra! hf
  have h₁ : 2*v ≤ e*v := Nat.mul_le_mul_right v hf
  have h₂ : q ≤ q*m := Nat.le_mul_of_pos_right _ (by omega)
  rw [Nat.mul_succ] at hy'
  omega

theorem factors {y : ℕ} {Q : Bag} (hQ : Primes Q) (hq : q % 2 = 1) (hm : m % 2 = 1)
    (hy : y+2 = (q+2)*m^2) (hd : D Q = (q+2)*y+2*q) (hn : N Q = 2*q*y) :
    ∃ (A B : Bag) (e : ℕ), Primes A ∧ Primes B ∧ A ∪ B = Q ∧ A.card + B.card = Q.card ∧
      D A + 2 = (q+2)*m ∧ D B = (q+2)*m+2 ∧ e ≤ 1 ∧
      N A + q = q*m+e*D A ∧ N B + e*D B = q*(m+1) := by
  let u := (q+2)*m-2
  let v := (q+2)*m+2
  have hqm : 3 ≤ (q+2)*m := by
    have : q+2 ≤ (q+2)*m := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hu : u+2 = (q+2)*m := Nat.sub_add_cancel (by omega)
  have hv : v = (q+2)*m+2 := rfl
  have ho : u % 2 = 1 := by
    have he := hu
    apply_fun (· % 2) at he
    rw [Nat.mul_mod, show (q+2)%2=1 by omega, hm] at he
    omega
  have hc : u.Coprime v := by
    rw [show v=4+u by omega, Nat.coprime_add_self_right]
    exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ho)).symm.pow_right 2
  have hvu : D Q = u*v := by
    rw [hd, hv]
    have hx : (u+2)*((q+2)*m) = (q+2)*(y+2) := by rw [hu,hy]; ring
    nlinarith only [hx,hu]
  obtain ⟨A,ht,ha,hb⟩ := recover_block hQ hc hvu
  have hN := partitionN hQ ht
  rw [hn, ha, hb] at hN
  have hqm' : q * (m-1) + q = q*m := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have he : N A*v+u*N (Q \ A) = q*(m-1)*v+u*(q*(m+1)) := by
    rw [mul_comm (N A), ← hN]
    have hx : (q*(m-1)+q)*v + (u+2)*(q*(m+1)) =
        q*m*((q+2)*m+2)+(q+2)*m*(q*(m+1)) := by rw [hqm',hu,hv]
    rw [hv] at hx ⊢
    nlinarith only [hx,congrArg (fun n => 2*q*n) hy]
  obtain ⟨e,he',hA,hB⟩ := shift hq hm hu hv hc he
  refine ⟨A, Q \ A, e, hQ.sub ht, hQ.sub sdiff_subset, union_sdiff_of_subset ht,
    by rw [add_comm, card_sdiff_add_card_eq_card ht], by rw [ha, hu],
    hb, he', by rw [ha, hA], by rw [hb, hB]⟩

theorem split8 {y : ℕ} {Q : Bag} (hQ : Primes Q) (hq : Nat.Prime q) (ho : q % 2 = 1)
    (hy : Nat.Prime y) (hm : m % 2 = 1) (hY : y+2 = (q+2)*m^2)
    (hne : q ≠ y) (e₀ : mass {2,q,y} * mass Q = 1) :
    ∃ (A B : Bag) (e : ℕ), Primes A ∧ Primes B ∧ A ∪ B = Q ∧ A.card + B.card = Q.card ∧
      D A + 2 = (q+2)*m ∧ D B = (q+2)*m+2 ∧ e ≤ 1 ∧
      N A + q = q*m+e*D A ∧ N B + e*D B = q*(m+1) ∧
      (A.card : R) = eps q - 1 + (e:R) ∧ (B.card : R) = eps q + 1 - (e:R) := by
  have h2q : 2 ≠ q := by omega
  have h2y : 2 ≠ y := by
    apply_fun (· % 2) at hY
    rw [sq, Nat.mul_mod, show (q+2)%2=1 by omega, Nat.mul_mod m m, hm] at hY
    omega
  have hp : Primes {2,q,y} := by
    intro p h
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact Nat.prime_two
    · exact hq
    · exact hy
  have hd : D Q = (q+2)*y+2*q := by
    rw [exchange hp hQ e₀]
    have hp₁ : Primes {y} := by simpa [Primes] using hy
    have hp₂ : Primes {q,y} := hp.sub (subset_insert _ _)
    rw [n_insert hp₂ Nat.prime_two (by simp [h2q,h2y]), n_insert hp₁ hq (by simp [hne])]
    simp [N,D,hne]
    ring
  have hn : N Q = 2*q*y := by
    rw [← exchange hQ hp (by rw [mul_comm,e₀])]
    simp [D,h2q,h2y,hne, mul_assoc]
  obtain ⟨A,B,e,hA,hB,hu,hc,ha,hb,he,h₁,h₂⟩ := factors hQ ho hm hY hd hn
  exact ⟨A,B,e,hA,hB,hu,hc,ha,hb,he,h₁,h₂, countA hA ho hm ha h₁, countB hB ho hm hb h₂⟩

#print axioms split8
end E307.Splice

