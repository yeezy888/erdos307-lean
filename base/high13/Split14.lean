import Odd14
import Far13
import Witness13

/-! The same union certificate also works on the 14 by 47 split. -/
namespace E307.Level14
open Finset
open E307.Level13 (primeUnion amgm cap59 cap60 middle addN unionN terminal
  loss prod8 penalty err Approx60 Bracket Row no_approx)
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096

structure Start (P Q : Bag) : Prop where
  hp : Primes P
  hq : Primes Q
  cp : P.card = 14
  cq : Q.card = 47
  eq : mass P * mass Q = 1

variable {P Q : Bag} {z : ℕ}

theorem Start.disj (h : Start P Q) : Disjoint P Q := separated h.hp h.hq h.eq

theorem Start.lb (h : Start P Q) : 2 ≤ mass P + mass Q :=
  amgm h.eq (mass_nonneg P) (mass_nonneg Q)

theorem Start.odd (h : Start P Q) : 2 ∉ P := by
  intro ht
  have oddD : D Q % 2 = 1 := by
    have hc : Nat.Coprime 2 (D Q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro p hp
      exact (Nat.coprime_primes Nat.prime_two (h.hq p hp)).mpr (by
        rintro rfl
        exact disjoint_left.mp h.disj ht hp)
    have hd := Nat.prime_two.coprime_iff_not_dvd.mp hc
    omega
  have hd := dvdD ht
  rw [exchange h.hq h.hp ((mul_comm _ _).trans h.eq)] at hd
  have hx := parity oddD
  rw [h.cq] at hx
  omega

theorem Start.huge (h : Start P Q) : 2^279 < D Q :=
  big47 h.hq h.cq (fun q hm => (h.hq q hm).two_le)

theorem Start.height (h : Start P Q) (hz : ∀ p ∈ P, p ≤ z) : 10^6 ≤ z := by
  have h1 : N P ≤ 14*z^13 := by
    calc
      N P ≤ ∑ _p ∈ P, z^13 := by
        apply sum_le_sum
        intro p hp
        have he : (P.erase p).card = 13 := by rw [card_erase_of_mem hp,h.cp]
        rw [← he]
        exact prod_le_pow_card _ _ _ (fun q hq => hz q (mem_erase.mp hq).2)
      _ = _ := by simp [h.cp]
  rw [← exchange h.hp h.hq h.eq] at h1
  by_contra! hl
  have hu := Nat.mul_le_mul_left 14 (Nat.pow_le_pow_left (show z ≤ 999999 by omega) 13)
  have := h.huge.trans_le (h1.trans hu)
  norm_num at this

structure WithMax (P Q : Bag) (z : ℕ) : Prop extends Start P Q where
  hz : z ∈ P
  high : ∀ p ∈ P, p ≤ z

theorem WithMax.block (h : WithMax P Q z) : (P.erase z).card = 13 := by
  rw [card_erase_of_mem h.hz,h.cp]

theorem WithMax.first (h : WithMax P Q z) : 1 / (z : ℚ) ≤ 1/10^6 := by
  have h1 := h.toStart.height h.high
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h1)

theorem WithMax.left (h : WithMax P Q z) : 2 ∉ P.erase z := by
  exact fun h2 => h.toStart.odd (mem_erase.mp h2).2

theorem WithMax.upper (h : WithMax P Q z) :
    mass P + mass Q < 2005911/1000000 := by
  have hd := Disjoint.mono_left (erase_subset z P) h.toStart.disj
  have hu := primeUnion (h.hp.sub (erase_subset z P)) h.hq
  have hc : (P.erase z ∪ Q).card = 60 := by
    rw [card_union_of_disjoint hd,h.block,h.cq]
  have hm := cap60 hu hc
  rw [show mass (P.erase z ∪ Q) = mass (P.erase z)+mass Q from sum_union hd] at hm
  linarith only [h.first,splitMass h.hz,hm]

theorem WithMax.massBounds (h : WithMax P Q z) :
    925/1000 < mass (P.erase z) ∧ mass (P.erase z) < 1081/1000 := by
  obtain ⟨hl, hu⟩ := middle (mass_nonneg P) h.eq h.upper
  have hz : 0 ≤ 1/(z : ℚ) := by positivity
  constructor <;> linarith only [h.first,splitMass h.hz,hl,hu,hz]

theorem WithMax.small (h : WithMax P Q z) : 1/(z:ℚ) ≤ 1/10^7 := by
  let G := P.erase z
  have hg : Primes G := h.hp.sub (erase_subset _ _)
  obtain ⟨T,hs,ht,hd⟩ := odd_block hg h.block h.left h.massBounds.1
  have hT : D T ≤ z^7 := by
    rw [← ht]
    exact prod_le_pow_card _ _ _ (fun q hq => h.high q (mem_erase.mp (hs hq)).2)
  have hb : D G = D (G \ T) * D T := (prod_sdiff hs).symm
  have hc : D P ≤ 17000000 * z^7 * z := by
    rw [←splitD h.hz,hb]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hd hT)
  have he : (D P:ℚ) * mass P = D Q := by
    rw [ratio h.hp,exchange h.hp h.hq h.eq]
  have hi : mass P < 1081/1000 := (middle (mass_nonneg P) h.eq h.upper).2
  have hz : 10^7 ≤ z := by
    by_contra! h0
    have hs' : D P ≤ 17000000 * (10^7)^7 * 10^7 :=
      hc.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h0.le _)) h0.le)
    have hu : (D P:ℚ) ≤ 17000000 * (10^7)^7 * 10^7 := by exact_mod_cast hs'
    have hl : (2:ℚ)^279 < D Q := by exact_mod_cast h.toStart.huge
    linarith only [he,hu,hl,mul_lt_mul_of_pos_left hi (posD' h.hp)]
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hz)

end E307.Level14

