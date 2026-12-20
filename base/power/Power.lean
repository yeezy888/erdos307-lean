import Total

open Finset
namespace E307.PS


/-!
# A power-saving upper bound for Erdős 307

All ordered pairs of finite prime sets are counted, with both products at most X.
The last inequality is expressed with natural numbers only. Taking a 48th root
gives a constant times X^(47/48) (log(2X))^8. It is not a nonexistence proof.
-/

noncomputable def solutions (X : ℕ) : Finset (Bag × Bag) := by
  classical
  exact (pool X ×ˢ pool X).filter fun z => mass z.1 * mass z.2 = 1

theorem mem_solutions {X : ℕ} {z : Bag × Bag} :
    z ∈ solutions X ↔ Primes z.1 ∧ Primes z.2 ∧ mass z.1 * mass z.2 = 1 ∧
      D z.1 ≤ X ∧ D z.2 ≤ X := by
  classical
  constructor
  · intro hz
    obtain ⟨h,hz⟩ := mem_filter.mp hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    obtain ⟨hp,ha⟩ := pool_ok X _ h₁
    obtain ⟨hq,hb⟩ := pool_ok X _ h₂
    exact ⟨hp,hq,hz,ha,hb⟩
  · rintro ⟨hp,hq,h,ha,hb⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨pool_mem hp ha,pool_mem hq hb⟩,h⟩

theorem rounding {X : ℕ} (hx : 0 < X) :
    ∃ T : ℕ, 1 < T ∧ X ≤ T^48 ∧ T^48 ≤ 2^48*X ∧ 16*T^48 ≤ 2^(Nat.log 2 X+52) := by
  let n := Nat.log 2 X
  let k := n/48 + 1
  have hk : 0 < k := Nat.succ_pos _
  have h₁ : n+1 ≤ k*48 := by unfold k;omega
  have h₂ : k*48 ≤ 48+n := by unfold k;omega
  refine ⟨2^k,one_lt_pow₀ (by decide) hk.ne',?_,?_,?_⟩
  · rw [←pow_mul]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).le.trans
      (Nat.pow_le_pow_right (by decide) h₁)
  · rw [←pow_mul]
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) h₂
    rw [pow_add] at h
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hx.ne'))
  · change 2^4*(2^k)^48 ≤ 2^(n+52)
    rw [←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

/-- A bound for any family satisfying just the original hypotheses with height X. -/
theorem power_saving {X : ℕ} (hx : 0 < X) (F : Finset (Bag × Bag))
    (h : ∀ z ∈ F, Primes z.1 ∧ Primes z.2 ∧ mass z.1 * mass z.2 = 1 ∧
      D z.1 ≤ X ∧ D z.2 ≤ X) :
    F.card^48 ≤ (2^80 * (Nat.log 2 X+52)^8)^48 * X^47 := by
  obtain ⟨T,ht,h₁,h₂,h₃⟩ := rounding hx
  have hh : ∀ z ∈ F, Bounded z T := by
    intro z hz
    obtain ⟨hp,hq,he,ha,hb⟩ := h z hz
    exact ⟨⟨hp,hq,he⟩,ha.trans h₁,hb.trans h₁⟩
  have hb := total ht (by omega : 0 < Nat.log 2 X+52) h₃ hh
  let J := Nat.log 2 X + 52
  calc
    _ ≤ (2^33*J^8*T^47)^48 := Nat.pow_le_pow_left hb _
    _ = (2^33*J^8)^48*(T^48)^47 := by rw [mul_pow,←pow_mul,←pow_mul T,Nat.mul_comm 47 48]
    _ ≤ (2^33*J^8)^48*(2^48*X)^47 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ 47)
    _ = _ := by
      rw [mul_pow (2^48) X,←mul_assoc,mul_pow (2^33),mul_pow (2^80),
        mul_right_comm ((2^33)^48) ((J^8)^48) ((2^48)^47),
        ←pow_mul 2 33,←pow_mul 2 48,←pow_add,←pow_mul 2 80]

theorem all_solutions {X : ℕ} (hx : 0 < X) :
    (solutions X).card^48 ≤ (2^80 * (Nat.log 2 X+52)^8)^48 * X^47 :=
  power_saving hx (solutions X) (fun _ hz => mem_solutions.mp hz)

#print axioms mem_solutions
#print axioms power_saving
#print axioms all_solutions
end E307.PS

