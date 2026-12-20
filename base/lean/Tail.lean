import FourShape
import Pratt

/-! A fixed support and one arbitrary fresh prime. -/
namespace E307
open Finset
set_option maxHeartbeats 1800000

def fixedList (f : ℕ) := f :: 283 :: ((List.range 272).filter fun p => decide (Nat.Prime p))
def fixedCore (f : ℕ) : Bag := (fixedList f).toFinset

theorem mem_fixed {f x : ℕ} :
    x ∈ fixedCore f ↔ x = f ∨ x = 283 ∨ (x ≤ 271 ∧ Nat.Prime x) := by
  simp [fixedCore, fixedList, Nat.lt_succ_iff]

theorem fixedValues {f d n : ℕ} (hp : Primes (fixedCore f)) (hn : (fixedList f).Nodup)
    (ht : tally (fixedList f) = (d,n)) : D (fixedCore f) = d ∧ N (fixedCore f) = n := by
  have hs := tally_sound _ hn (fun i hi => (hp i (List.mem_toFinset.mpr hi)).pos)
  rw [ht] at hs
  change D (fixedCore f) = d ∧ (d : ℚ) * mass (fixedCore f) = n at hs
  refine ⟨hs.1,?_⟩
  have h := ratio hp
  rw [hs.1,hs.2] at h
  exact_mod_cast h.symm

theorem monotoneN {A B : Bag} (hp : Primes B) (h : A ⊆ B) : N A ≤ N B := by
  have hd : D A ≤ D B :=
    Nat.le_of_dvd (posD hp) (prod_dvd_prod_of_subset A B (fun i => i) h)
  have hm : mass A ≤ mass B := by
    apply Finset.sum_le_sum_of_subset_of_nonneg h
    intros
    positivity
  have hn : (N A : ℚ) ≤ N B := by
    rw [← ratio (hp.sub h), ← ratio hp]
    exact mul_le_mul (by exact_mod_cast hd) hm (mass_nonneg A) (posD' hp).le
  exact_mod_cast hn

theorem unionN {P Q : Bag} (hp : Primes P) (hq : Primes Q) (e : mass P * mass Q = 1) :
    N (P ∪ Q) = D P ^ 2 + D Q ^ 2 := by
  have hu : Primes (P ∪ Q) := fun p h => (mem_union.mp h).elim (hp p) (hq p)
  have hd := separated hp hq e
  have hD : D (P ∪ Q) = D P * D Q := prod_union hd
  have hS : mass (P ∪ Q) = mass P + mass Q := sum_union hd
  have h : (N (P ∪ Q) : ℚ) = (D P : ℚ)^2 + (D Q : ℚ)^2 := by
    rw [← ratio hu, hD, hS, Nat.cast_mul]
    calc
      _ = (D Q : ℚ)*((D P : ℚ)*mass P) + (D P : ℚ)*((D Q : ℚ)*mass Q) := by ring
      _ = _ := by
        rw [ratio hp, ratio hq, ← exchange hp hq e, ← exchange hq hp (by rw [mul_comm,e])]
        ring
  exact_mod_cast h

theorem last_le {C P Q : Bag} {z : ℕ} (hp : Primes P) (hq : Primes Q)
    (e : mass P * mass Q = 1) (hc : Primes C) (hu : P ∪ Q = insert z C) (hz : z ∈ P) :
    z ≤ N C := by
  have hs : Q ⊆ C := by
    intro p h
    have ht : p ∈ P ∪ Q := mem_union_right _ h
    rw [hu,mem_insert] at ht
    exact ht.resolve_left (fun he => disjoint_left.mp (separated hp hq e) (he.symm ▸ hz) h)
  have hh := Nat.le_of_dvd (posD hp) (dvdD hz)
  rw [exchange hq hp (by rw [mul_comm,e])] at hh
  exact hh.trans (monotoneN hc hs)

theorem tail_equations {C P Q : Bag} {z : ℕ} (hp : Primes P) (hq : Primes Q)
    (e : mass P * mass Q = 1) (hz : z ∉ C) (hu : P ∪ Q = insert z C) :
    Primes C ∧ Nat.Prime z ∧ z ≤ N C ∧
    (D P + D Q)^2 = (N C + 2*D C)*z + D C := by
  have hU : Primes (P ∪ Q) := fun p h => (mem_union.mp h).elim (hp p) (hq p)
  have hc : Primes C := hU.sub (by rw [hu]; exact subset_insert _ _)
  have hm : z ∈ P ∪ Q := by rw [hu]; simp
  have hn : z ≤ N C := by
    rcases mem_union.mp hm with h|h
    · exact last_le hp hq e hc hu h
    · exact last_le hq hp (by rw [mul_comm,e]) hc (by rw [union_comm,hu]) h
  refine ⟨hc,hU z hm,hn,?_⟩
  have he : (P ∪ Q).erase z = C := by rw [hu, erase_insert hz]
  have h1 := splitN hU hm
  have h2 := splitD hm
  have hd : D (P ∪ Q) = D P * D Q := prod_union (separated hp hq e)
  rw [he, unionN hp hq e] at h1
  rw [he, hd] at h2
  nlinarith only [h1,h2]

theorem tail_range {n d z s : ℕ} (hd : 0 < d) (hz : z ≤ n)
    (he : s^2 = (n+2*d)*z+d) : s < n+2*d := by
  have hm : (n+2*d)*z ≤ (n+2*d)*n := Nat.mul_le_mul_left _ hz
  by_contra! h
  have h1 := Nat.pow_le_pow_left h 2
  nlinarith [show 1 ≤ d by omega]

theorem reject_tail {s a d z : ℕ} (ha : 0 < a) (he : s^2 = a*z + d) (hp : Nat.Prime z)
    (c m : ℕ) (test : s^2 = a*c+d ∧ m ∣ c ∧ m ≠ 1 ∧ m ≠ c) : False := by
  obtain ⟨hr,hm,h1,h2⟩ := test
  have hzc : z = c := Nat.eq_of_mul_eq_mul_left ha (Nat.add_right_cancel (he.symm.trans hr))
  subst z
  exact ((Nat.dvd_prime hp).mp hm).elim h1 h2

end E307
