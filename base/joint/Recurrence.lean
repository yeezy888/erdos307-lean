import PrimeMass
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases
namespace E307.Joint
open Finset
set_option maxHeartbeats 2000000

/-! The remaining branch of the collaborator's deletion descent, written
    at odd indices 2j+1. The notation a,b is for the residual products.
    This file only imports elementary prime-set facts. -/

def step (x : ℕ) (t : ℕ × ℕ) : ℕ × ℕ :=
  let y := x*t.1+t.2
  (t.1+y,y)

def ab (x : ℕ) : ℕ → ℕ × ℕ
  | 0 => (x+2,x+1)
  | j+1 => step x (step x (ab x j))

def Pval (a b : ℕ) := b^2+a*(a-b)
def Qval (x a : ℕ) := (x+1)*a^2+1

structure Branch (x j : ℕ) (S T : Bag) : Prop where
  hj : 0 < j
  hs : Primes S
  ht : Primes T
  da : D S = (ab x j).1
  db : D T = (ab x j).2
  na : N S = x*(ab x j).1+(ab x j).2
  nb : N T+(ab x j).2 = (ab x j).1
  pp : Nat.Prime (Pval (ab x j).1 (ab x j).2)
  pq : Nat.Prime (Qval x (ab x j).1)

def Agree (m : ℕ) (a b : ℕ × ℕ) : Prop :=
  a.1 ≡ b.1 [MOD m] ∧ a.2 ≡ b.2 [MOD m]

instance (m : ℕ) (a b : ℕ × ℕ) : Decidable (Agree m a b) := by
  unfold Agree Nat.ModEq
  infer_instance

variable {m x y i j : ℕ} {a b c : ℕ × ℕ}

theorem Agree.trans (u : Agree m a b) (v : Agree m b c) : Agree m a c :=
  ⟨u.1.trans v.1,u.2.trans v.2⟩

theorem Agree.next (e : x ≡ y [MOD m]) (u : Agree m a b) :
    Agree m (step x a) (step y b) := by
  have h := (e.mul u.1).add u.2
  exact ⟨u.1.add h,h⟩

theorem agree_x (e : x ≡ y [MOD m]) (j : ℕ) : Agree m (ab x j) (ab y j) := by
  induction j with
  | zero => exact ⟨e.add (Nat.ModEq.refl _),e.add (Nat.ModEq.refl _)⟩
  | succ j ih => exact (ih.next e).next e

theorem period {r : ℕ} (h : Agree m (ab x r) (ab x 0)) (j : ℕ) :
    Agree m (ab x (r+j)) (ab x j) := by
  induction j with
  | zero => exact h
  | succ j ih => exact (ih.next (Nat.ModEq.refl _)).next (Nat.ModEq.refl _)

theorem reduce_index {r : ℕ} (h : Agree m (ab x r) (ab x 0)) (hr : 0 < r) (j : ℕ) :
    Agree m (ab x j) (ab x (j%r)) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j < r
    · rw [Nat.mod_eq_of_lt hj]
      exact ⟨Nat.ModEq.refl _, Nat.ModEq.refl _⟩
    · have hv : r ≤ j := by omega
      have hu := period h (j-r)
      rw [Nat.add_sub_of_le hv] at hu
      rw [Nat.mod_eq_sub_mod hv]
      exact hu.trans (ih (j-r) (by omega))

theorem prime_mem {S : Bag} (hs : Primes S) {p : ℕ} (hp : Nat.Prime p)
    (h : p ∣ D S) : p ∈ S := by
  by_contra hn
  apply hp.coprime_iff_not_dvd.mp _ h
  apply Nat.coprime_prod_right_iff.mpr
  intro r hr
  exact (Nat.coprime_primes hp (hs r hr)).mpr (by rintro rfl; contradiction)

theorem lift {S : Bag} (hs : Primes S) {p : ℕ} (hp : Nat.Prime p)
    (h : p ∣ D S) : p*N S ≡ D S [MOD p^2] := by
  have hm := prime_mem hs hp h
  have he : N S = N (S.erase p)*p+D (S.erase p) := by
    have h0 : (0:ℚ) < p := by exact_mod_cast hp.pos
    have hh : (N S:ℚ) = N (S.erase p)*(p:ℚ)+D (S.erase p) := by
      rw [← ratio hs,← ratio (hs.sub (erase_subset _ _)),← splitD hm,← splitMass hm]
      push_cast
      field_simp
    exact_mod_cast hh
  rw [he,← splitD hm,show p*(N (S.erase p)*p+D (S.erase p)) =
        p^2*N (S.erase p)+D (S.erase p)*p by ring]
  exact Nat.ModEq.modulus_mul_add

theorem bounds (x j : ℕ) : x+2 ≤ (ab x j).1 ∧ x+1 ≤ (ab x j).2 ∧
    (ab x j).2 ≤ (ab x j).1 := by
  induction j with
  | zero => simp [ab]
  | succ j ih =>
    simp only [ab,step]
    omega

theorem large (hx : 3 ≤ x) (hj : 0 < j) :
    101 < Pval (ab x j).1 (ab x j).2 ∧ 101 < Qval x (ab x j).1 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨h1,h2,_⟩ := bounds x i
  have h3 := Nat.mul_le_mul hx (show 5 ≤ (ab x i).1 by omega)
  have hb : 19 ≤ (ab x (i+1)).2 := by simp only [ab, step]; omega
  have ha := (bounds x (i+1)).2.2
  have ha' := Nat.pow_le_pow_left (show 19 ≤ (ab x (i+1)).1 by omega) 2
  have hb' := Nat.pow_le_pow_left hb 2
  simp only [Nat.succ_eq_add_one]
  unfold Pval Qval
  constructor
  · omega
  · rw [Nat.add_mul,one_mul]
    omega

end E307.Joint

