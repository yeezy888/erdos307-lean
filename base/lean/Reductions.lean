import Tail

/-! Algebra underlying the two finite searches. None of their outputs are
    imported into the unconditional theorems. -/
namespace E307
open Finset
set_option maxHeartbeats 1200000

/-- The local congruence used in the search with a single fresh prime. -/
theorem local_square {P Q : Bag} (hp : Primes P) (hq : Primes Q)
    (e : mass P * mass Q = 1) {p : ℕ} (hm : p ∈ P) :
    N Q ≡ p * D Q [MOD p^2] := by
  have hh : p * D Q = N Q + p^2 * N (P.erase p) := by
    rw [exchange hp hq e, ← exchange hq hp (by rw [mul_comm,e]), splitN hp hm, ← splitD hm]
    ring
  rw [hh]
  show N Q % p^2 = (N Q + p^2 * N (P.erase p)) % p^2
  rw [Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod]

def Local (G H : Bag) : Prop := ∀ p ∈ G, N H ≡ p * D H [MOD p^2]

theorem one_split {P Q W : Bag} {z : ℕ} (hp : Primes P) (hq : Primes Q)
    (e : mass P * mass Q = 1) (hz : z ∈ P) (hf : z ∉ W) (hu : P ∪ Q = insert z W) :
    ∃ G H : Bag, G ∪ H = W ∧ Disjoint G H ∧ Local G H ∧ N H = D G * z ∧
    D H = z*N G + D G := by
  have hd := separated hp hq e
  refine ⟨P.erase z,Q,?_,hd.mono_left (erase_subset z P),?_,?_,?_⟩
  · have hn := disjoint_left.mp hd hz
    ext p
    have h : p ∈ P ∪ Q ↔ p ∈ insert z W := by rw [hu]
    simp only [mem_union,mem_insert] at h
    simp only [mem_union,mem_erase]
    by_cases he : p = z
    · subst p; simp [hf,hn]
    · tauto
  · exact fun _ h => local_square hp hq e (mem_erase.mp h).2
  · rw [splitD hz, exchange hq hp (by rw [mul_comm,e])]
  · rw [exchange hp hq e,splitN hp hz]

def det (G H : Bag) := D G * D H - N G * N H

def ArithmeticTest (G H : Bag) : Prop :=
  D G ∣ N H ∨ D H ∣ N G ∨
  (det G H ∣ D H ^ 2 + D G * N H ∧ det G H ∣ D G ^ 2 + D H * N G)

theorem ArithmeticTest.flip {G H : Bag} (h : ArithmeticTest G H) : ArithmeticTest H G := by
  have ht : det G H = det H G := by unfold det; rw [mul_comm (D G),mul_comm (N G)]
  unfold ArithmeticTest at h ⊢
  rw [ht] at h
  tauto

theorem opposite_dvd {g h n m u v : ℕ} (h1 : h*v = u*n + g) (h2 : g*u = v*m + h) :
    g*h - n*m ∣ h^2 + g*m := by
  have he : g*h*u = h^2 + g*m + n*m*u := by
    calc
      _ = h*(g*u) := by ring
      _ = (h*v)*m + h^2 := by rw [h2]; ring
      _ = _ := by rw [h1]; ring
  exact ⟨u, by rw [Nat.sub_mul, he, Nat.add_sub_cancel]⟩

theorem opposite_test {P Q G H : Bag} {u v : ℕ} (hp : Primes P) (hq : Primes Q)
    (e : mass P * mass Q = 1) (hu : u ∈ P) (hv : v ∈ Q)
    (eg : P.erase u = G) (eh : Q.erase v = H) : ArithmeticTest G H := by
  have h1 : D H*v = u*N G + D G := by
    rw [← eg,← eh,splitD hv,exchange hp hq e,splitN hp hu]
  have h2 : D G*u = v*N H + D H := by
    rw [← eg,← eh,splitD hu,exchange hq hp (by rw [mul_comm,e]),splitN hq hv]
  refine Or.inr (Or.inr ⟨opposite_dvd h1 h2,?_⟩)
  unfold det
  rw [mul_comm (D G) (D H),mul_comm (N G) (N H)]
  exact opposite_dvd h2 h1

theorem restrict_one {P Q W : Bag} {u v : ℕ} (hd : Disjoint P Q)
    (hu : u ∉ W) (_hv : v ∉ W) (h : P ∪ Q = insert u (insert v W))
    (_hp : u ∈ P) (hq : v ∈ Q) : P.erase u = P ∩ W := by
  ext p
  simp only [mem_erase,mem_inter]
  constructor
  · rintro ⟨hn,hm⟩
    have ht : p ∈ P ∪ Q := mem_union_left _ hm
    rw [h,mem_insert,mem_insert] at ht
    exact ⟨hm,(ht.resolve_left hn).resolve_left (fun he => disjoint_left.mp hd (he ▸ hm) hq)⟩
  · rintro ⟨hm,hw⟩
    exact ⟨fun he => hu (he ▸ hw),hm⟩

theorem restrict_none {P Q W : Bag} {u v : ℕ} (hd : Disjoint P Q)
    (h : P ∪ Q = insert u (insert v W)) (hp : u ∈ P) (hp' : v ∈ P) : Q ∩ W = Q := by
  apply inter_eq_left.mpr
  intro p hm
  have ht : p ∈ P ∪ Q := mem_union_right _ hm
  rw [h,mem_insert,mem_insert] at ht
  exact (ht.resolve_left (fun he => disjoint_left.mp hd hp (he ▸ hm))).resolve_left
    (fun he => disjoint_left.mp hd hp' (he ▸ hm))

theorem test_two {P Q W : Bag} {u v : ℕ} (hp : Primes P) (hq : Primes Q)
    (e : mass P * mass Q = 1) (hu : u ∉ W) (hv : v ∉ W)
    (h : P ∪ Q = insert u (insert v W)) : ArithmeticTest (P ∩ W) (Q ∩ W) := by
  have hd := separated hp hq e
  have hu' : u ∈ P ∪ Q := by rw [h]; simp
  have hv' : v ∈ P ∪ Q := by rw [h]; simp
  have h' : Q ∪ P = insert v (insert u W) := by rw [union_comm,h,insert_comm]
  rcases mem_union.mp hu' with hpu | hqu <;> rcases mem_union.mp hv' with hpv | hqv
  · left
    rw [restrict_none hd h hpu hpv, ← exchange hq hp (by rw [mul_comm,e])]
    exact prod_dvd_prod_of_subset _ _ _ inter_subset_left
  · exact opposite_test hp hq e hpu hqv (restrict_one hd hu hv h hpu hqv)
      (restrict_one hd.symm hv hu h' hqv hpu)
  · exact (opposite_test hq hp (by rw [mul_comm,e]) hqu hpv
      (restrict_one hd.symm hu hv (by rw [union_comm,h]) hqu hpv)
      (restrict_one hd hv hu (by rw [h,insert_comm]) hpv hqu)).flip
  · right; left
    rw [restrict_none hd.symm h' hqv hqu, ← exchange hp hq e]
    exact prod_dvd_prod_of_subset _ _ _ inter_subset_left

end E307
