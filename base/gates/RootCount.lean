import RootCover
open Finset
namespace E307.PS.Gate

variable {x y : Bag × Bag} {A B C P Q S : Bag} {p q d H T J : ℕ} {F : Finset (Bag × Bag)}

variable {n a b u v r s L X g y₀ z₀ : ℕ} {i j : ℤ}

variable {M : Finset ℕ}

/-- Height T^96 matches the product of two sides of height at most T^48. -/
theorem many_codes (hl : 0 < L) (ht : 1 < T) (hj : 16*T^48 ≤ 2^(64*L))
    (hf : ∀ n ∈ M, Repeated L n ∧ n ≤ 2^L ∧ 8*L*n ≤ T^96) :
    M.card ≤ 2^94 * L^12 * T^47 := by
  classical
  let f (z : Code) := (pool (T^48) ×ˢ pool (T^48)).filter (fun x => Limited (unpack z) (64*L) x T)
  let w (z : Code) := (f z).image (fun x => D x.1 * D x.2)
  have hc : M.card ≤ (codes L).card*(2^33 * (64*L)^8 * T^47) := by
    apply cover_count (f:=w)
    · intro n hn
      obtain ⟨h,h₁,h₂⟩ := hf n hn
      obtain ⟨z,hz,x,hx,he⟩ := recover h h₁ h₂
      exact ⟨z,hz,mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_product.mpr
        ⟨pool_mem hx.1.1 hx.2.1, pool_mem hx.1.2.1 hx.2.2⟩,hx⟩,he⟩⟩
    · intro z _
      apply card_image_le.trans
      exact affine_count (k:=unpack z) ht (by omega : 0 < 64*L) hj (fun _ h => (mem_filter.mp h).2)
  apply hc.trans
  apply (Nat.mul_le_mul_right _ (code_count hl)).trans
  exact le_of_eq (by ring)

theorem round_product (hx : 0 < X) (hl : 2 ≤ L) (hb : X ≤ 2^L) :
    ∃ T : ℕ, 1 < T ∧ 8*L*X ≤ T^96 ∧ T^96 ≤ 2^99*L*X ∧ 16*T^48 ≤ 2^(64*L) := by
  let u := 8*L*X
  have hu : 0 < u := by unfold u;positivity
  let n := Nat.log 2 u
  let k := n/96+1
  have h₀ : 0 < k := Nat.succ_pos _
  have h₁ : n+1 ≤ k*96 := by unfold k;omega
  have h₂ : k*96 ≤ 96+n := by unfold k;omega
  have h₃ : (2^k)^96 ≤ 2^99*L*X := by
    rw [←pow_mul]
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) h₂
    rw [pow_add] at h
    exact (h.trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hu.ne'))).trans
      (le_of_eq (by unfold u;ring))
  refine ⟨2^k,one_lt_pow₀ (by decide) h₀.ne',?_,h₃,?_⟩
  · rw [←pow_mul]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) u).le.trans
      (Nat.pow_le_pow_right (by decide) h₁)
  · calc
      16*(2^k)^48 ≤ 16*(2^k)^96 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) (by decide))
      _ ≤ 16*(2^99*L*X) := Nat.mul_le_mul_left _ h₃
      _ ≤ 16*(2^99*2^L*2^L) := Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le) hb)
      _ = 2^(103+L+L) := by rw [pow_add,pow_add];ring
      _ ≤ 2^(64*L) := Nat.pow_le_pow_right (by decide) (by omega)

set_option exponentiation.threshold 14000 in
/-- A square-root saving for repeated small roots, uniform in the window parameter. -/
theorem repeat_bound (hx : 0 < X) (hl : 2 ≤ L) (hb : X ≤ 2^L)
    (hf : ∀ n ∈ M, Repeated L n ∧ n ≤ X) :
    M.card^96 ≤ (2^143*L^13)^96 * X^47 := by
  obtain ⟨T,ht,h₁,h₂,h₃⟩ := round_product hx hl hb
  have hL : 0 < L := by omega
  have hh := many_codes (M:=M) hL ht h₃ fun n hn =>
    ⟨(hf n hn).1,(hf n hn).2.trans hb,(Nat.mul_le_mul_left _ (hf n hn).2).trans h₁⟩
  calc
    _ ≤ (2^94*L^12*T^47)^96 := Nat.pow_le_pow_left hh _
    _ = (2^94*L^12)^96*(T^96)^47 := by rw [mul_pow,←pow_mul T,←pow_mul T,Nat.mul_comm 47 96]
    _ ≤ (2^94*L^12)^96*(2^99*L*X)^47 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ 47)
    _ = 2^(94*96+99*47)*L^(12*96+47)*X^47 := by
      rw [mul_pow (2^94),mul_pow (2^99*L),mul_pow (2^99),←pow_mul,←pow_mul,←pow_mul]
      rw [pow_add,pow_add]
      rw [←mul_assoc _ _ (X^47), mul_mul_mul_comm (2^(94*96)) (L^(12*96)) (2^(99*47)) (L^47)]
    _ ≤ 2^(143*96)*L^(13*96)*X^47 := Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 94*96+99*47 ≤ 143*96)) (Nat.pow_le_pow_right hL (by decide : 12*96+47 ≤ 13*96)))
    _ = _ := by rw [mul_pow (2^143),←pow_mul,←pow_mul]

#print axioms repeat_bound
end E307.PS.Gate

