import Deletion
open Finset
namespace E307.Det

set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 4096

variable {a b u v p q r s K : ℕ}

/-- If a short signed relation existed, the side with smaller cofactor
    would contain a very large deleted prime. -/
lemma skew (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b)
    (hu : u ≤ 2*a) (hv : v ≤ 2*b)
    (hp : K*p=b^2+a*v) (hq : K*q=a^2+b*u) (hK : 10^41 < K)
    (hr : a*b ≤ 13*(p+q)) :
    a*K ≤ 14*b ∧ 7*10^39*a ≤ b ∧ 1000 ≤ p := by
  have h : a*b*K ≤ 13*(b^2+5*a*b) := by
    calc
      _ = K*(a*b) := mul_comm _ _
      _ ≤ K*(13*(p+q)) := Nat.mul_le_mul_left _ hr
      _ = 13*((b^2+a*v)+(a^2+b*u)) := by rw [← hp,← hq]; ring
      _ ≤ _ := by nlinarith only [Nat.mul_le_mul_left a hv,Nat.mul_le_mul_left b hu,Nat.mul_le_mul_left a hab]
  have h₁ : a*K ≤ 13*b+65*a := by
    apply Nat.le_of_mul_le_mul_right _ hb
    nlinarith only [h]
  have h₂ : 65*a ≤ b := by
    have ht : 910*a ≤ a*K := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have h₃ : a*K ≤ 14*b := by omega
  have h₄ : 7*10^39*a ≤ b := by
    have ht : (14*(7*10^39))*a ≤ a*K := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have h₅ : K ≤ 14*b := by
    have he := Nat.mul_le_mul_left K (show 1 ≤ a from ha)
    rw [mul_one,mul_comm K] at he
    exact he.trans h₃
  refine ⟨h₃,h₄,?_⟩
  by_contra! hs
  have ht : K*p ≤ 14*b*1000 := Nat.mul_le_mul (by omega) hs.le
  have hl : 14001*b ≤ b*b := Nat.mul_le_mul_right _ (by omega)
  rw [← pow_two] at hl
  omega

lemma tiny (ha : 0 < a) (hab : a ≤ b) (hu : u ≤ 2*a)
    (h₁ : a*K ≤ 14*b) (h₂ : 7*10^39*a ≤ b) (h₃ : 210 ≤ a)
    (h₄ : a*p ≤ 2*10^150) (h₅ : 5*(b*q) ≤ 6*(a*p))
    (h₆ : a*b ≤ 13*(p+q)) :
    13*K + 13*(a*u) < b := by
  have he : q ≤ 2*p := by
    apply Nat.le_of_mul_le_mul_left _ ha
    nlinarith only [Nat.mul_le_mul_right q hab,h₅,Nat.zero_le (a*p)]
  have ht : a*b ≤ 39*p := by omega
  have hb : a*a*b ≤ 78*10^150 := by
    have hz : a*a*b ≤ 39*(a*p) := by nlinarith only [Nat.mul_le_mul_left a ht]
    omega
  have hm : a ≤ 3*10^37 := by
    by_contra! h
    have hq := Nat.mul_le_mul_left (a*a) h₂
    have hu' : 7*10^39*(a*a*a) ≤ 78*10^150 := by nlinarith only [hq,hb]
    have hl : (3*10^37)*(3*10^37)*(3*10^37) ≤ a*a*a :=
      Nat.mul_le_mul (Nat.mul_le_mul h.le h.le) h.le
    omega
  have hl : 210*K ≤ 14*b := (Nat.mul_le_mul_right K h₃).trans h₁
  have hj : a*u ≤ 6*10^37*a := by
    rw [mul_comm a u]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

end E307.Det

