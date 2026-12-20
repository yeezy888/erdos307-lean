import Core19
/-! Absence of original problem solutions on any support certified by the
    between-squares checker. Exhaustiveness of the support generator is separate. -/
open Finset
namespace E307.Dec19.Leaves

def jet : List ℕ → ℕ × ℕ
  | [] => (1,0)
  | p::xs => let z := jet xs; (p*z.1,p*z.2+z.1)

lemma jet_val (xs : List ℕ) (hx : xs.Nodup) :
    jet xs = (D xs.toFinset,N xs.toFinset) := by
  induction xs with
  | nil => simp [jet, D, N]
  | cons p xs ih =>
    obtain ⟨hp,hu⟩ := List.nodup_cons.mp hx
    have hp' : p ∉ xs.toFinset := by simpa
    simp only [jet, ih hu, List.toFinset_cons, Prod.mk.injEq]
    constructor
    · simp [D, prod_insert hp']
    · unfold N
      rw [sum_insert hp', erase_insert hp', add_comm _ (D _), mul_sum]
      congr 1
      apply sum_congr rfl
      intro i hi
      have h : i ≠ p := ne_of_mem_of_not_mem hi hp'
      rw [erase_insert_of_ne h.symm]
      unfold D
      rw [prod_insert (notMem_mono (erase_subset i xs.toFinset) hp')]

lemma unionJet {A B : Bag} (ha : Primes A) (hb : Primes B) (e : mass A * mass B = 1) :
    D (A ∪ B) = D A * D B ∧ N (A ∪ B) = D A ^ 2 + D B ^ 2 := by
  have hd := separated ha hb e
  have hab : Primes (A ∪ B) := by
    intro p hp
    exact (mem_union.mp hp).elim (ha p) (hb p)
  have hd' : D (A ∪ B) = D A * D B := prod_union hd
  have hm : mass (A ∪ B) = mass A + mass B := sum_union hd
  have hr : (N (A ∪ B) : ℚ) = (D A : ℚ)^2+(D B : ℚ)^2 := by
    rw [← ratio hab, hd', Nat.cast_mul, hm]
    calc
      _ = (D A : ℚ) * (D B * mass B) + (D B : ℚ) * (D A * mass A) := by ring
      _ = _ := by
        rw [ratio ha,ratio hb, ← exchange ha hb e, ← exchange hb ha (by rw [mul_comm,e])]
        ring
  exact ⟨hd', by exact_mod_cast hr⟩

def certificate (xs : List ℕ) (r : ℕ) : Bool :=
  let z := jet xs
  decide (r*r + 2*z.1 < z.2 ∧ z.2 < (r+1)*(r+1) + 2*z.1)

lemma ruleOut {xs : List ℕ} {r : ℕ} (cert : certificate xs r = true)
    (hu : xs.Nodup) {A B : Bag} (ha : Primes A) (hb : Primes B)
    (hAB : xs.toFinset = A ∪ B) : mass A * mass B ≠ 1 := by
  intro e
  have h := unionJet ha hb e
  simp only [certificate,jet_val xs hu,hAB,h.1,h.2,decide_eq_true_eq] at cert
  obtain ⟨h1,h2⟩ := cert
  rcases le_total (D A) (D B) with hle|hle
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hle
    rcases le_or_gt k r with hkr|hkr
    · rw [hk] at h1
      nlinarith [Nat.mul_self_le_mul_self hkr]
    · rw [hk] at h2
      nlinarith [Nat.mul_self_le_mul_self (Nat.succ_le_of_lt hkr)]
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hle
    rcases le_or_gt k r with hkr|hkr
    · rw [hk] at h1
      nlinarith [Nat.mul_self_le_mul_self hkr]
    · rw [hk] at h2
      nlinarith [Nat.mul_self_le_mul_self (Nat.succ_le_of_lt hkr)]

def valid (z : List ℕ × ℕ) := certificate z.1 z.2 && decide z.1.Nodup

theorem certified_list (L : List (List ℕ × ℕ)) (ok : L.all valid = true)
    {A B : Bag} (ha : Primes A) (hb : Primes B)
    (hAB : ∃ z ∈ L, z.1.toFinset = A ∪ B) : mass A * mass B ≠ 1 := by
  obtain ⟨z,hz,h⟩ := hAB
  have checked := List.all_eq_true.mp ok z hz
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at checked
  exact ruleOut checked.1 checked.2 ha hb h

#print axioms certified_list
end E307.Dec19.Leaves
