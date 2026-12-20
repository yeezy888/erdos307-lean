import Short
open Finset
namespace E307.Det

set_option maxHeartbeats 2500000

/-- The coefficient bounds are applied to the two deleted primes only. -/
def Short (a b p q : ℕ) : Prop :=
  ∃ r s : ℕ, 0 < r ∧ r ≤ 13 ∧ 0 < s ∧ s ≤ 13 ∧
    (a*b ∣ r*p+s*q ∨ (r*p ≡ s*q [MOD a*b] ∧ r*p ≠ s*q))

lemma swap {a b p q} (h : Short a b p q) : Short b a q p := by
  obtain ⟨r,s,hr,hr',hs,hs',hh⟩ := h
  refine ⟨s,r,hs,hs',hr,hr',?_⟩
  rw [mul_comm b a,add_comm]
  exact hh.imp_right (fun k => ⟨k.1.symm,k.2.symm⟩)

lemma relation_high {a b p q : ℕ} (h : Short a b p q) (hp : Nat.Prime p) :
    a*b ≤ 13*(p+q) := by
  obtain ⟨r,s,hr,hr',hs,hs',hh⟩ := h
  have hu : r*p+s*q ≤ 13*(p+q) := by
    rw [mul_add]; exact Nat.add_le_add (Nat.mul_le_mul_right _ hr') (Nat.mul_le_mul_right _ hs')
  by_contra! ht
  rcases hh with hh|hh
  · exact (not_le.mpr ht) ((Nat.le_of_dvd (Nat.add_pos_left (Nat.mul_pos hr hp.pos) _) hh).trans hu)
  exact hh.2 (hh.1.eq_of_lt_of_lt (by omega) (by omega))

lemma block_relation {a b p q K u : ℕ} (h : Short a b p q)
    (h₁ : p*u+a=b*q) (h₂ : K*q=a^2+b*u)
    (ha : 210 ≤ a) (hk : 0 < K)
    (hd : a.Coprime K) (he : b.Coprime p)
    (hsize : 13*K+13*(a*u)<b) : False := by
  obtain ⟨r,s,hr,hr',_,hs',hh⟩ := h
  have hl : r*K+s*(a*u)<b := lt_of_le_of_lt
    (Nat.add_le_add (Nat.mul_le_mul_right _ hr') (Nat.mul_le_mul_right _ hs')) hsize
  have hx : p*(a*u)+K*q=b*(a*q+u) := by
    calc
      _ = a*(p*u+a)+b*u := by rw [h₂];ring
      _ = _ := by rw [h₁];ring
  have hz : p*(s*(a*u))+K*(s*q) ≡ 0 [MOD b] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    exact ⟨s*(a*q+u),by
      rw [show p*(s*(a*u))+K*(s*q)=s*(p*(a*u)+K*q) by ring,hx];ring⟩
  rcases hh with hh|hh
  · have ht := (Nat.modEq_zero_iff_dvd.mpr (dvd_trans (dvd_mul_left _ _) hh)).mul_left K
    rw [mul_zero,mul_add,show K*(r*p)=p*(r*K) by ring] at ht
    have hm := Nat.ModEq.add_right_cancel (Nat.ModEq.refl (K*(s*q))) (ht.trans hz.symm)
    have hq := Nat.ModEq.cancel_left_of_coprime he.gcd_eq_one hm
    have ee := hq.eq_of_lt_of_lt (by omega) (by omega)
    have hb : a ∣ r := hd.dvd_of_dvd_mul_right (by rw [ee,mul_left_comm]; exact dvd_mul_right _ _)
    exact (not_le.mpr (by omega : r < a)) (Nat.le_of_dvd hr hb)
  · have ht := (hh.1.of_dvd (dvd_mul_left b a)).mul_left K
    rw [show K*(r*p)=p*(r*K) by ring] at ht
    have hm := (ht.add_left (p*(s*(a*u)))).trans hz
    rw [add_comm, ← mul_add,← mul_zero p] at hm
    have hq := Nat.ModEq.cancel_left_of_coprime he.gcd_eq_one hm
    have ee := hq.eq_of_lt_of_lt hl (by omega)
    have hpos := Nat.mul_pos hr hk
    omega

end E307.Det

