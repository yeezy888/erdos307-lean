import Bounds13

/-! Reduction to a 12-element block, a large last prime and an odd 48-element side. -/
namespace E307.Level13
open Finset
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

theorem addN {S : Bag} {r : ℕ} (hs : Primes S) (hr : r ∈ S) :
    N S = N (S.erase r) * r + D (S.erase r) := by
  have h0 : (0 : ℚ) < r := by exact_mod_cast (hs r hr).pos
  have h : (N S : ℚ) = N (S.erase r)*(r : ℚ) + D (S.erase r) := by
    rw [← ratio hs, ← ratio (hs.sub (erase_subset r S)), ← splitMass hr, ← splitD hr]
    push_cast
    field_simp
  exact_mod_cast h

theorem amgm {x y : ℚ} (e : x*y=1) (hx : 0 ≤ x) (hy : 0 ≤ y) : 2 ≤ x+y := by
  by_contra! h
  nlinarith [sq_nonneg (x-y), mul_pos (sub_pos.mpr h) (show 0 < 2+(x+y) by linarith)]

theorem primeUnion {P Q : Bag} (hp : Primes P) (hq : Primes Q) : Primes (P ∪ Q) :=
  fun p hm => (mem_union.mp hm).elim (hp p) (hq p)

structure Start (P Q : Bag) : Prop where
  hp : Primes P
  hq : Primes Q
  cp : P.card = 13
  cq : Q.card = 48
  eq : mass P * mass Q = 1

variable {P Q : Bag} {z : ℕ}

theorem Start.disj (h : Start P Q) : Disjoint P Q := separated h.hp h.hq h.eq

theorem Start.lb (h : Start P Q) : 2 ≤ mass P + mass Q :=
  amgm h.eq (mass_nonneg P) (mass_nonneg Q)

theorem Start.even (h : Start P Q) : 2 ∈ P := by
  by_contra hn
  have oddD : D P % 2 = 1 := by
    have hc : Nat.Coprime 2 (D P) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro p hp
      exact (Nat.coprime_primes Nat.prime_two (h.hp p hp)).mpr (by rintro rfl; contradiction)
    have hd := Nat.prime_two.coprime_iff_not_dvd.mp hc
    omega
  have hnq : 2 ∉ Q := by
    intro h2
    have hd := dvdD h2
    rw [exchange h.hp h.hq h.eq] at hd
    have hx := parity oddD
    rw [h.cp] at hx
    omega
  have hc : (P ∪ Q).card = 61 := by rw [card_union_of_disjoint h.disj, h.cp, h.cq]
  have hu := primeUnion h.hp h.hq
  have hl : ∀ q ∈ P ∪ Q, 3 ≤ q := by
    intro q hq
    have hx := (hu q hq).two_le
    have h3 : q ≠ 2 := by rintro rfl; simp [hn,hnq] at hq
    omega
  have hh := cap61 hu hc hl
  rw [show mass (P ∪ Q) = mass P + mass Q from sum_union h.disj] at hh
  exact hh.not_ge h.lb

theorem Start.huge (h : Start P Q) : 2^294 < D Q := by
  apply big48 h.hq h.cq
  intro q hq
  have hx := (h.hq q hq).two_le
  have hne : q ≠ 2 := by
    rintro rfl
    exact disjoint_left.mp h.disj h.even hq
  omega

theorem Start.height (h : Start P Q) (hz : ∀ p ∈ P, p ≤ z) : 10^7 ≤ z := by
  have h1 : N P ≤ 13*z^12 := by
    calc
      N P ≤ ∑ _p ∈ P, z^12 := by
        apply sum_le_sum
        intro p hp
        have he : (P.erase p).card = 12 := by rw [card_erase_of_mem hp,h.cp]
        rw [← he]
        exact prod_le_pow_card _ _ _ (fun q hq => hz q (mem_erase.mp hq).2)
      _ = _ := by simp [h.cp]
  rw [← exchange h.hp h.hq h.eq] at h1
  by_contra! hl
  have hu := Nat.mul_le_mul_left 13 (Nat.pow_le_pow_left (show z ≤ 9999999 by omega) 12)
  have := h.huge.trans_le (h1.trans hu)
  norm_num at this

structure WithMax (P Q : Bag) (z : ℕ) : Prop extends Start P Q where
  hz : z ∈ P
  high : ∀ p ∈ P, p ≤ z

theorem WithMax.dozen (h : WithMax P Q z) : (P.erase z).card = 12 := by
  rw [card_erase_of_mem h.hz,h.cp]

theorem WithMax.small (h : WithMax P Q z) : 1 / (z : ℚ) ≤ 1/10^7 := by
  have h1 := h.toStart.height h.high
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h1)

theorem WithMax.left (h : WithMax P Q z) : 2 ∈ P.erase z := by
  have h1 := h.toStart.height h.high
  exact mem_erase.mpr ⟨by omega,h.toStart.even⟩

theorem WithMax.upper (h : WithMax P Q z) :
    mass P + mass Q < 2005911/1000000 := by
  have hd := Disjoint.mono_left (erase_subset z P) h.toStart.disj
  have hu := primeUnion (h.hp.sub (erase_subset z P)) h.hq
  have hc : (P.erase z ∪ Q).card = 60 := by
    rw [card_union_of_disjoint hd,h.dozen,h.cq]
  have hm := cap60 hu hc
  rw [show mass (P.erase z ∪ Q) = mass (P.erase z)+mass Q from sum_union hd] at hm
  linarith only [h.small,splitMass h.hz,hm]

theorem middle {x y : ℚ} (hx : 0 ≤ x) (he : x*y=1)
    (hu : x+y<2005911/1000000) : 9255/10000 < x ∧ x < 1081/1000 := by
  have h1 := mul_le_mul_of_nonneg_left hu.le hx
  constructor
  · by_contra! h
    nlinarith only [h1,he,h,sq_nonneg (x-9255/10000)]
  · by_contra! h
    nlinarith only [h1,he,h,sq_nonneg (x-1081/1000)]

theorem WithMax.massBounds (h : WithMax P Q z) :
    925/1000 < mass (P.erase z) ∧ mass (P.erase z) < 1081/1000 := by
  obtain ⟨hl, hu⟩ := middle (mass_nonneg P) h.eq h.upper
  have hz : 0 ≤ 1/(z : ℚ) := by positivity
  constructor <;> linarith only [h.small,splitMass h.hz,hl,hu,hz]

end E307.Level13

