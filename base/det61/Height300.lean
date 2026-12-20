import Signed
import Data08

/-! All inputs are finite prime sets. No external computation premise. -/
namespace E307
open Finset
set_option maxHeartbeats 2500000

theorem gap59 (G H : Finset ℕ)
    (hg : ∀ p ∈ G, Nat.Prime p) (hh : ∀ p ∈ H, Nat.Prime p)
    (hd : Disjoint G H) (hc : (G ∪ H).card = 59)
    (h : N G*N H ≤ D G*D H) :
    10^41 + N G*N H < D G*D H :=
  Det.gap59_of_all Det.branch0 hg hh hd hc h

theorem gap59_rat (G H : Finset ℕ)
    (hg : ∀ p ∈ G, Nat.Prime p) (hh : ∀ p ∈ H, Nat.Prime p)
    (hd : Disjoint G H) (hc : (G ∪ H).card = 59)
    (h : (∑ p ∈ G, 1/(p : ℚ)) * (∑ p ∈ H, 1/(p : ℚ)) ≤ 1) :
    (∏ p ∈ G ∪ H, (p : ℚ)) * (1 - (∑ p ∈ G, 1/(p : ℚ)) * (∑ p ∈ H, 1/(p : ℚ))) > 10^41 := by
  change mass G*mass H ≤ 1 at h
  have h₀ : 0 < (D G : ℚ)*D H := mul_pos (posD' hg) (posD' hh)
  have he : (D G : ℚ)*D H*(mass G*mass H) = (N G : ℚ)*N H := by
    rw [← ratio hg,← ratio hh]; ring
  have hi := mul_le_mul_of_nonneg_left h h₀.le
  rw [he,mul_one] at hi
  have hn := gap59 G H hg hh hd hc (by exact_mod_cast hi)
  have hq : 10^41+(N G : ℚ)*N H < (D G : ℚ)*D H := by exact_mod_cast hn
  have hf : (∏ p ∈ G ∪ H, (p : ℚ)) = (D G : ℚ)*D H := by
    rw [← Nat.cast_prod, show (∏ p ∈ G ∪ H, p) = D G*D H from prod_union hd,Nat.cast_mul]
  rw [hf,mul_sub,mul_one]
  change (D G : ℚ)*D H-(D G : ℚ)*D H*(mass G*mass H) > 10^41
  rw [he]
  linarith only [hq]

theorem height300 (P Q : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (hc : (P ∪ Q).card = 61)
    (e : (∑ p ∈ P, 1 / (p : ℚ)) * (∑ q ∈ Q, 1 / (q : ℚ)) = 1) :
    (∏ p ∈ P ∪ Q, p) < 10^300 := Det.height_of_all Det.branch0 hp hq e hc

theorem no_short61 (P Q : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (hc : (P ∪ Q).card = 61)
    (e : (∑ p ∈ P, 1 / (p : ℚ)) * (∑ q ∈ Q, 1 / (q : ℚ)) = 1)
    {p q r s : ℕ} (h : p ∈ P) (k : q ∈ Q)
    (hr : 1 ≤ r) (hr' : r ≤ 13) (hs : 1 ≤ s) (hs' : s ≤ 13) :
    let C := (∏ x ∈ P.erase p, x)*(∏ x ∈ Q.erase q, x)
    ¬ C ∣ r*p+s*q ∧ (r*p ≡ s*q [MOD C] → r*p=s*q) := by
  have hh := Det.no_short Det.branch0 hp hq e hc h k
  constructor
  · intro he
    exact hh ⟨r,s,hr,hr',hs,hs',Or.inl he⟩
  · intro he
    by_contra! hf
    exact hh ⟨r,s,hr,hr',hs,hs',Or.inr ⟨he,hf⟩⟩

theorem no_signed61 (P Q : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (hc : (P ∪ Q).card = 61)
    (e : (∑ p ∈ P, 1 / (p : ℚ)) * (∑ q ∈ Q, 1 / (q : ℚ)) = 1)
    {p q : ℕ} (h : p ∈ P) (k : q ∈ Q) :
    let C := (∏ x ∈ P.erase p, x)*(∏ x ∈ Q.erase q, x)
    ¬ C ∣ p+q ∧ ¬ p ≡ q [MOD C] := by
  have hh := no_short61 P Q hp hq hc e h k (r:=1) (s:=1) le_rfl (by decide) le_rfl (by decide)
  simp only [one_mul] at hh
  exact ⟨hh.1,fun hm => disjoint_left.mp (separated hp hq e) h ((hh.2 hm).symm ▸ k)⟩

end E307
#print axioms E307.gap59
#print axioms E307.gap59_rat
#print axioms E307.height300
#print axioms E307.no_short61
#print axioms E307.no_signed61

