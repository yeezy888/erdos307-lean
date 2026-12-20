import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A finite, ordered pool of primes is divided at an adjacent pair of flags.
This proof concerns the splitting rule, not the generation of the pool or the
implementation of the recursion, hashing, or integer arithmetic in C++.
-/

namespace E307.Frontier19

theorem drop_flag {n : ℕ} (f : ℕ → Prop) (start : f 0) (stop : ¬ f n) :
    ∃ i, i < n ∧ f i ∧ ¬ f (i+1) := by
  induction n with
  | zero => exact False.elim (stop start)
  | succ n ih =>
    by_cases h : f n
    · exact ⟨n,Nat.lt_succ_self n,h,stop⟩
    obtain ⟨i,hi,hl,hr⟩ := ih h
    exact ⟨i,Nat.lt_succ_of_lt hi,hl,hr⟩

def score (A B w c : ℤ) := B*c - A*w

lemma conservative {A B w c W C : ℤ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hw : W ≤ w) (hc : c ≤ C) : score A B w c ≤ score A B W C := by
  unfold score
  exact sub_le_sub (mul_le_mul_of_nonneg_left hc hB) (mul_le_mul_of_nonneg_left hw hA)

theorem adjacent_tables {n : ℕ} (l v r t : ℕ → ℤ) (T : ℤ)
    (cost : ∀ i, i ≤ n → l i + v i + r i ≤ T)
    (first : l 0 ≤ t 0) (last : t n < l n) :
    ∃ i, i < n ∧ l i ≤ t i ∧ r (i+1) ≤ T - v (i+1) - t (i+1) - 1 := by
  obtain ⟨i,hi,hk,hx⟩ := drop_flag (n := n) (fun i => l i ≤ t i)
    first (not_le.mpr last)
  change ¬ l (i+1) ≤ t (i+1) at hx
  exact ⟨i,hi,hk,by have h := cost (i+1) hi; omega⟩

/-- On a key coordinate not present in the prefix both values are generated.
On a present key coordinate equality is necessary. -/
def allowed {ι : Type*} (active : ι → Prop) (sig key : ι → Bool) :=
  ∀ i, active i → key i = sig i

theorem keys {ι : Type*} (active : ι → Prop) (left right : ι → Bool) :
    (∀ i, active i → left i = right i) ↔
    ∃ key, allowed active left key ∧ key = right := by
  constructor
  · intro h
    exact ⟨right,fun i hi => (h i hi).symm,rfl⟩
  rintro ⟨key,h,rfl⟩ i hi
  exact (h i hi).symm

theorem chunks (j total cap : ℕ) (pos : 0 < cap) (hj : j < total) :
    ∃ b i, i < cap ∧ b * cap + i = j ∧ b * cap < total := by
  have e : (j/cap)*cap+j%cap = j := by
    rw [Nat.mul_comm,Nat.div_add_mod]
  exact ⟨j/cap,j%cap,Nat.mod_lt _ pos,e,by omega⟩

#print axioms drop_flag
#print axioms conservative
#print axioms adjacent_tables
#print axioms keys
#print axioms chunks
end E307.Frontier19
