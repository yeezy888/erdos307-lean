import Barrier
import FourControl

namespace E307
open Finset
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 4096

/-- A single approximation to the common reference sum suffices for
    every small positive slope a and integer d in this range. -/
theorem uniform_gap {s w : ℚ} {a d t : ℕ} (app : Near s) (clr : Clears s w t)
    (ha : 0 < a) (ha' : a ≤ 600) (ht : 0 < t) (ht' : t ≤ 10^63)
    (hw : 0 < (d : ℚ) - (a : ℚ)*w) :
    1 ≤ 2 * (10 : ℚ)^68 * t * ((d : ℚ) - (a : ℚ)*w) := by
  obtain ⟨c,k,hc,hl,hu⟩ := app
  obtain ⟨j,hj⟩ := clr
  let i : ℤ := (a : ℤ)*c*j + (t : ℤ)*((c : ℤ)*d - (a : ℤ)*k)
  let δ := (c : ℚ)*s - k
  have ht0 : (0 : ℚ) < t := by exact_mod_cast ht
  have ha0 : (0 : ℚ) < a := by exact_mod_cast ha
  have hd : 0 < δ := hl
  have hi : (i : ℚ) = (t : ℚ) * (a*δ + c*((d : ℚ) - (a : ℚ)*w)) := by
    unfold i δ
    push_cast
    rw [← hj]
    ring
  have hi0 : (0 : ℚ) < i := by
    rw [hi]
    exact mul_pos ht0 (add_pos_of_pos_of_nonneg (mul_pos ha0 hd) (mul_nonneg (by positivity) hw.le))
  have hi1 : (1 : ℚ) ≤ i := by
    have hh : 0 < i := by exact_mod_cast hi0
    exact_mod_cast (show 1 ≤ i by omega)
  have hsmall : 2 * (t : ℚ) * a ≤ 10^67 := by
    have hnat : 2*t*a ≤ 10^67 :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 ht') ha').trans (by decide +kernel)
    exact_mod_cast hnat
  have hδ : 2 * (t : ℚ) * a * δ ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hsmall hd.le
    have h2 := (le_div_iff₀ (by norm_num : (0 : ℚ) < 10^67)).mp hu
    exact h1.trans ((mul_comm _ _).trans_le h2)
  have hc' : (c : ℚ) ≤ 10^68 := by exact_mod_cast hc
  have hg := mul_le_mul_of_nonneg_right hc' (mul_pos ht0 hw).le
  linarith only [hi,hi1,hδ,hg]

theorem four_force_68 (P Q : Finset ℕ) (hp : Primes P) (hq : Primes Q)
    (ht : P.card = 4) (e : mass P * mass Q = 1) : 68 ≤ (P ∪ Q).card := by
  by_contra! h
  obtain ⟨hc,⟨r,f,hu,hl,hm⟩,⟨a,d,ha,ha',hd,hd',he⟩⟩ := four_data hp hq ht e (by omega)
  obtain ⟨hH,hT⟩ := four_bounds hc hu hl hm
  let t := D (R \ Q) * D (Q \ R)
  have hr : ∀ p ∈ R, 0 < p := by
    intro p hp'
    have h5 := (fits (lo := 5) (hi := 331) hp').1
    omega
  have hclr : Clears (mass R) (mass Q) t := clear_sdiff hr (fun p h' => (hq p h').pos)
  have ht0 : 0 < t := Nat.mul_pos
    (Finset.prod_pos (fun p hh => hr p (mem_sdiff.mp hh).1))
    (Finset.prod_pos (fun p hh => (hq p (mem_sdiff.mp hh).1).pos))
  have hd0 : (0 : ℚ) < d := by exact_mod_cast hd
  have hw : 0 < (d : ℚ) - (a : ℚ) * mass Q :=
    pos_of_mul_pos_left (by rw [he]; positivity) (posD' hq).le
  have hgap := uniform_gap pool64.2.2 hclr ha ha' ht0 hT hw
  have hbound : D Q ≤ 2 * 10^68 * t * 600^2 := by
    have h1 := mul_le_mul_of_nonneg_right hgap (posD' hq).le
    rw [one_mul, mul_assoc (2 * (10 : ℚ)^68 * t), he] at h1
    have h2 : D Q ≤ 2 * 10^68 * t * d^2 := by exact_mod_cast h1
    exact h2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd' 2))
  have hfin : D R ≤ 2 * 10^68 * 600^2 * (10^26)^2 := by
    apply Nat.le_of_mul_le_mul_right _ ht0
    have hbal : D R * t = D Q * D (R \ Q)^2 := prod_balance R Q
    rw [hbal]
    calc
      _ ≤ (2 * 10^68 * t * 600^2) * (10^26)^2 := Nat.mul_le_mul hbound (Nat.pow_le_pow_left hH 2)
      _ = _ := by ring
  exact (by decide +kernel : ¬ (10^129 : ℕ) ≤ 2 * 10^68 * 600^2 * (10^26)^2)
    (pool64.2.1.trans hfin)

theorem four_symmetric (P Q : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (h4 : P.card = 4 ∨ Q.card = 4)
    (e : (∑ p ∈ P, 1 / (p : ℚ)) * (∑ q ∈ Q, 1 / (q : ℚ)) = 1) :
    68 ≤ (P ∪ Q).card := by
  rcases h4 with h | h
  · exact four_force_68 P Q hp hq h e
  · rw [union_comm]
    exact four_force_68 Q P hq hp h (by rw [mul_comm]; exact e)

end E307
#print axioms E307.four_symmetric
