import LayerLarge

open Finset
namespace E307.PS

variable {A B S : Bag} {s t : Finset Bag} {c : ℤ}
  {p q : Aux} {U V T J R K z : ℕ} {P : Finset Aux}

variable {F : Finset (Bag × Bag)}

set_option maxHeartbeats 800000
variable {L : Finset Bag} {a b X : ℕ}


/-!
# Signed square layers of the arithmetic derivative
For n squarefree, count solutions n' + c n = z^2, z>0.
Remove the primes only when c=0. All other integer shifts of logarithmic size
are allowed uniformly, including the two signs forced by Erdős 307.
-/
theorem round_sixth (hx : 0 < X) :
    ∃ T : ℕ, 3 ≤ T ∧ X ≤ T^6 ∧ T^6 ≤ 2^12*X ∧ 2*T^6 ≤ 2^(Nat.log 2 X+13) := by
  let n := Nat.log 2 X
  let k := n/6+2
  have h₀ : 2 ≤ k := by unfold k;omega
  have h₁ : n+1 ≤ k*6 := by unfold k;omega
  have h₂ : k*6 ≤ 12+n := by unfold k;omega
  refine ⟨2^k,(by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) h₀),?_,?_,?_⟩
  · rw [←pow_mul]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).le.trans
      (Nat.pow_le_pow_right (by decide) h₁)
  · rw [←pow_mul]
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) h₂
    rw [pow_add] at h
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hx.ne'))
  · change 2^1*(2^k)^6 ≤ 2^(n+13)
    rw [←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem square_layer (hx : 0 < X) (hc : c.natAbs ≤ Nat.log 2 X + 13)
    (h : ∀ S ∈ L, Layer c X S) :
    L.card^6 ≤ (2^25*(Nat.log 2 X+13)^6)^6 * X^5 := by
  obtain ⟨T,ht,h₁,h₂,h₃⟩ := round_sixth hx
  have hb : ∀ S ∈ L, Layer c (T^6) S := by
    intro S hS
    obtain ⟨hp,hd,he⟩ := h S hS
    exact ⟨hp,hd.trans h₁,he⟩
  let J := Nat.log 2 X+13
  have hh := layer_height ht (by omega : 0 < Nat.log 2 X+13) h₃ hc hb
  calc
    _ ≤ (2^15*J^6*T^5)^6 := Nat.pow_le_pow_left hh _
    _ = (2^15*J^6)^6*(T^6)^5 := by rw [mul_pow,←pow_mul T,←pow_mul T,Nat.mul_comm 5 6]
    _ ≤ (2^15*J^6)^6*(2^12*X)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ 5)
    _ = _ := by
      rw [mul_pow (2^12) X,←mul_assoc,mul_pow (2^15),mul_pow (2^25),
        mul_right_comm ((2^15)^6) ((J^6)^6) ((2^12)^5),
        ←pow_mul 2 15,←pow_mul 2 12,←pow_add,←pow_mul 2 25]

noncomputable def layerSet (c : ℤ) (X : ℕ) : Finset Bag := by
  classical
  exact (pool X).filter (Layer c X)

theorem in_layer {S : Bag} : S ∈ layerSet c X ↔ Layer c X S := by
  classical
  exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨pool_mem h.1 h.2.1,h⟩⟩

theorem all_layers (hx : 0 < X) (hc : c.natAbs ≤ Nat.log 2 X+13) :
    (layerSet c X).card^6 ≤ (2^25*(Nat.log 2 X+13)^6)^6 * X^5 :=
  square_layer hx hc (fun _ h => in_layer.mp h)

theorem minus_two (hx : 0 < X) (hs : ∀ S ∈ L, Primes S ∧ D S ≤ X ∧
    ∃ z : ℕ, 0 < z ∧ N S = 2*D S + z^2) :
    L.card^6 ≤ (2^25*(Nat.log 2 X+13)^6)^6 * X^5 := by
  apply square_layer (c:=-2) hx (by simp)
  intro S h
  obtain ⟨hp,hd,k,hk,he⟩ := hs S h
  refine ⟨hp,hd,Or.inl (by decide),k,hk,?_⟩
  rw [he];push_cast;ring

theorem plus_two (hx : 0 < X) (hs : ∀ S ∈ L, Primes S ∧ D S ≤ X ∧
    ∃ z : ℕ, 0 < z ∧ N S + 2*D S = z^2) :
    L.card^6 ≤ (2^25*(Nat.log 2 X+13)^6)^6 * X^5 := by
  apply square_layer (c:=2) hx (by simp)
  intro S h
  obtain ⟨hp,hd,k,hk,he⟩ := hs S h
  exact ⟨hp,hd,Or.inl (by decide),k,hk,by exact_mod_cast he⟩

theorem sol_union {x : Bag × Bag} (hx : Sol x) :
    Primes (x.1 ∪ x.2) ∧ D (x.1 ∪ x.2) = D x.1*D x.2 ∧
    N (x.1 ∪ x.2) = (D x.1)^2 + (D x.2)^2 ∧ D x.1 ≠ D x.2 := by
  have hd := separated hx.1 hx.2.1 hx.2.2
  have hp : Primes (x.1 ∪ x.2) := fun i h => (mem_union.mp h).elim (hx.1 i) (hx.2.1 i)
  refine ⟨hp,prod_union hd,?_,?_⟩
  · have he : (x.1 ∪ x.2) \ x.1 = x.2 := by
      ext i
      rw [mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_left h.2,fun h =>
        ⟨Or.inr h,fun hh => disjoint_left.mp hd hh h⟩⟩
    rw [n_union hp (subset_union_left : x.1 ⊆ x.1 ∪ x.2),he,
      ← exchange hx.1 hx.2.1 hx.2.2,← exchange hx.2.1 hx.1 hx.flip.2.2]
    ring
  · intro e
    obtain ⟨p,hp'⟩ := (no_empty hx.2.2).1
    exact disjoint_left.mp hd hp' ((d_inj hx.1 hx.2.1 e) ▸ hp')

theorem forced_layers {x : Bag × Bag} (hx : Sol x) (h : D x.1*D x.2 ≤ X) :
    x.1 ∪ x.2 ∈ layerSet (-2) X ∧ x.1 ∪ x.2 ∈ layerSet 2 X := by
  obtain ⟨hp,hd,hn,hne⟩ := sol_union hx
  have h₁ := posD hx.1
  have h₂ := posD hx.2.1
  rw [in_layer,in_layer]
  constructor
  · refine ⟨hp,hd.le.trans h,Or.inl (by decide),((D x.1:ℤ)-D x.2).natAbs,by omega,?_⟩
    rw [hd,hn,Int.natCast_natAbs, sq_abs]
    push_cast;ring
  · refine ⟨hp,hd.le.trans h,Or.inl (by decide),D x.1 + D x.2,by omega,?_⟩
    rw [hd,hn];push_cast;ring

#print axioms in_layer
#print axioms square_layer
#print axioms all_layers
#print axioms minus_two
#print axioms plus_two
#print axioms forced_layers

end E307.PS

