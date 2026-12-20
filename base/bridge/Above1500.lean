import Frame5.Region
import Erdos307

/-! This optional module composes Qiao's public small_end theorem
    with the two new endpoint exclusions. The local four main results
    do not depend on the external project. -/
namespace E307
open Finset
open Erdos307.Next61.Scenario283 Erdos307.Next61.FrameFive

theorem seed_insert_eq (u : ℕ) : seed ∪ {u} = fixedCore u := by
  ext p
  simp only [seed,mem_union,mem_singleton,mem_insert,mem_filter,mem_range,mem_fixed]
  have h : p < 272 ↔ p ≤ 271 := by omega
  rw [h]
  tauto

theorem above1500_left {P Q : Finset ℕ} {u v : ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (e : (∑ p ∈ P, 1 / (p : ℚ)) * (∑ q ∈ Q, 1 / (q : ℚ)) = 1)
    (h : P ∪ Q = (seed ∪ {u}) ∪ {v}) (hu : u ∉ seed) (hv : v ∉ seed) (hne : u ≠ v) :
    1500 < u := by
  by_contra! hs
  have hqiao := small_end hp hq (by simpa only [one_div] using e) h hu hv hne hs
  have hn : v ∉ fixedCore u := by rw [← seed_insert_eq]; simp [hv,hne.symm]
  have h' : P ∪ Q = insert v (fixedCore u) := by
    rw [h,seed_insert_eq]
    ext p
    simp
  simp only [pending,List.mem_cons,List.not_mem_nil,or_false] at hqiao
  rcases hqiao with rfl | rfl
  · exact exclude_1087 P Q v hp hq hn h' e
  · exact exclude_1471 P Q v hp hq hn h' e

/-- The other prime has no assumed upper bound. -/
theorem above1500 {P Q : Finset ℕ} {u v : ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (e : (∑ p ∈ P, 1 / (p : ℚ)) * (∑ q ∈ Q, 1 / (q : ℚ)) = 1)
    (h : P ∪ Q = (seed ∪ {u}) ∪ {v}) (hu : u ∉ seed) (hv : v ∉ seed) (hne : u ≠ v) :
    1500 < u ∧ 1500 < v := by
  have hs : P ∪ Q = (seed ∪ {v}) ∪ {u} := by
    rw [h,union_assoc,union_assoc,union_comm ({u} : Finset ℕ) {v}]
  exact ⟨above1500_left hp hq e h hu hv hne, above1500_left hp hq e hs hv hu hne.symm⟩
end E307

#print axioms Erdos307.Next61.FrameFive.small_end
#print axioms E307.above1500
