import RectSieve

open Finset
namespace E307.PS

variable {A B S : Bag} {s t : Finset Bag} {c : ℤ}
  {p q : Aux} {U V T J R K z : ℕ} {P : Finset Aux}

variable {F : Finset (Bag × Bag)}

set_option maxHeartbeats 800000

/-! Parameter arithmetic for the 5/6 estimate. -/
theorem layer_cost {L M : ℕ} (hj : 0 < J) (hl : 0 < L) (hr : T ≤ 4*J*L)
    (hu : U ≤ 2*T^4) (hv : V ≤ 2*T^4) (huv : U*V ≤ 4*T^6)
    (he : M*L^2 ≤ 2*T*((U+V)*L^2+2*(U*V)*(5*J)^2)) :
    M ≤ 6408*J^4*T^5 := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hl : 0 < L^2)
  apply he.trans
  have hj' : 1 ≤ J^4 := Nat.pow_pos hj
  have haa : U*V ≤ 4*T^4*(4*J*L)^2 := by
    calc
      _ ≤ _ := huv
      _ = 4*T^4*T^2 := by ring
      _ ≤ _ := by gcongr
  have hbb : U+V ≤ 4*T^4*J^4 := le_trans (by omega : U+V ≤ 4*T^4)
    (Nat.le_mul_of_pos_right _ hj')
  calc
    _ ≤ 2*T*((4*T^4*J^4)*L^2+2*(4*T^4*(4*J*L)^2)*(5*J)^2) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ hbb)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ haa)))
    _ = _ := by ring

theorem layer_box_bound (hT : 3 ≤ T) (hj : 0 < J) (hr : T ≤ 2^J)
    (hu : U ≤ 2*T^4) (hv : V ≤ 2*T^4) (huv : U*V ≤ 4*T^6)
    (hu' : 0 < U) (hv' : 0 < V) (hu₂ : U ≤ 2^J) (hv₂ : V ≤ 2^J)
    (hf : F ⊆ pool U ×ˢ pool V) (he : ∀ x ∈ F, Fits c J x) :
    F.card ≤ 6408*J^4*T^5 := by
  obtain ⟨P,hP,hL,hR⟩ := test_primes hT hr
  exact layer_cost hj hL hR hu hv huv (layer_sieve (pool_ok U) (pool_ok V)
    hu₂ hv₂ hu' hv' hP (by omega : 0 < T) hf he)

/-- Include c=0 when S is not a singleton. The singleton family would supply every prime. -/
def Layer (c : ℤ) (X : ℕ) (S : Bag) :=
  Primes S ∧ D S ≤ X ∧ (c ≠ 0 ∨ S.card ≠ 1) ∧
    ∃ z : ℕ, 0 < z ∧ (N S:ℤ) + c*D S = (z:ℤ)^2

theorem root_bound (hj : 0 < J) (ht : T^6 ≤ 2^J) (hc : c.natAbs ≤ J)
    (hp : Primes S) (hd : D S ≤ T^6) (hz : (N S:ℤ) + c*D S = (z:ℤ)^2) :
    z ≤ 2*J*T^3 := by
  have hl := (n_small hp hd).trans (Nat.mul_le_mul_right _ (card_pow hp (hd.trans ht)))
  have hc' : c*(D S:ℤ) ≤ ((J*T^6:ℕ):ℤ) := by
    apply le_trans (mul_le_mul_of_nonneg_right (by omega : c ≤ (J:ℤ)) (Int.natCast_nonneg (D S)))
    exact_mod_cast Nat.mul_le_mul_left J hd
  have hb : z^2 ≤ 2*J*T^6 := by
    have he : (z:ℤ)^2 ≤ ((2*J*T^6:ℕ):ℤ) := by
      rw [←hz,show 2*J*T^6 = J*T^6 + J*T^6 by ring,Nat.cast_add]
      exact add_le_add (by exact_mod_cast hl) hc'
    exact_mod_cast he
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  exact hb.trans ((Nat.mul_le_mul_right (T^6) (by nlinarith : 2*J ≤ 4*J^2)).trans (le_of_eq (by ring)))

theorem root_bits (hj : 0 < J) (ht : T^6 ≤ 2^J) (hz : z ≤ 2*J*T^3) :
    z ≤ 2^(3*J) := by
  have h₁ : T^3 ≤ 2^J := (show T^3 ≤ T^6 by
    rw [show T^6 = (T^3)^2 by ring]; nlinarith [sq_nonneg (T^3 - 1:ℕ)]).trans ht
  have h₂ : 2 ≤ 2^J := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ J from hj)
  exact hz.trans ((Nat.mul_le_mul (Nat.mul_le_mul h₂ Nat.lt_two_pow_self.le) h₁).trans
    (le_of_eq (by rw [←pow_add,←pow_add,show J+J+J=3*J by omega])))

theorem fitted_split (hj : 0 < J) (ht : T^6 ≤ 2^J) (hc : c.natAbs ≤ J)
    (h : Layer c (T^6) S) (ha : A ⊆ S) :
    Fits c J (A,S \ A) := by
  obtain ⟨hp,hd,_,z,hz,e⟩ := h
  refine ⟨z,hz,root_bits hj ht (root_bound hj ht hc hp hd e),?_⟩
  change value c A (S \ A) = _
  rw [←e,n_union hp ha,split_prod ha]
  unfold value
  push_cast
  ring

end E307.PS

