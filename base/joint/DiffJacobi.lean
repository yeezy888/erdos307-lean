import DiffDelete
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-! A Jacobi-symbol obstruction in the collaborator's descent.
The second evaluation uses the square (h+1)^2 instead of prime-by-prime Euler tests. -/
namespace E307.Diff
open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {x y a b u v p q K t : ℕ}


theorem root_prime {p z : ℕ} (_hp : Nat.Prime p) (hp' : Odd p)
    (h : p ∣ z^2+1) : p%4=1 := by
  have h1 : p%2=1 := Nat.odd_iff.mp hp'
  have h2 : p%4 ≠ 3 := by
    intro he
    have hm : (-1:ℤ) ≡ (z:ℤ)^2 [ZMOD (p:ℤ)] := by
      rw [Int.modEq_iff_dvd,sub_neg_eq_add]
      exact_mod_cast h
    have ht := jacobiSym.mod_left' (b:=p) hm
    rw [jacobiSym.at_neg_one hp',ZMod.χ₄_nat_three_mod_four he,jacobiSym.pow_left] at ht
    nlinarith only [ht,sq_nonneg (jacobiSym (z:ℤ) p)]
  omega

theorem multiple {u v a b : ℕ} (he : v=u*b+a) :
    jacobiSym (v:ℤ) b = jacobiSym (a:ℤ) b := by
  apply jacobiSym.mod_left'
  rw [he]
  simp

theorem own_symbol {T : Bag} (ht : Primes T) (ho : Odd (D T))
    (h4 : ∀ p ∈ T, p%4=1) : jacobiSym (N T:ℤ) (D T) = 1 := by
  induction T using Finset.induction_on with
  | empty => simp [D]
  | @insert p T hp ih =>
    have hp' : p ∈ insert p T := mem_insert_self _ _
    have pp := ht p hp'
    have hs := ht.sub (subset_insert p T)
    have hd : D (insert p T) = p*D T := prod_insert hp
    have hn : N (insert p T) = N T*p+D T := by
      rw [SumCase.addN ht hp',erase_insert hp]
    have hb : Odd (D T) := Nat.odd_mul.mp (hd ▸ ho) |>.2
    have h₁ : jacobiSym (N (insert p T):ℤ) p = jacobiSym (D T:ℤ) p := multiple hn
    have h₂ : jacobiSym (N (insert p T):ℤ) (D T) = jacobiSym ((p*N T:ℕ):ℤ) (D T) :=
      multiple (u:=1) (by rw [hn]; ring)
    have hc : p.Coprime (D T) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro r hr
      exact (Nat.coprime_primes pp (hs r hr)).mpr (by rintro rfl;contradiction)
    have hj := jacobiSym.sq_one (a:=(p:ℤ)) (b:=D T)
      (by rw [Int.gcd_natCast_natCast]; exact hc.gcd_eq_one)
    rw [hd,jacobiSym.mul_right' _ pp.ne_zero (posD hs).ne',h₁,h₂,Nat.cast_mul,
      jacobiSym.mul_left,ih hs hb (fun q hq => h4 q (mem_insert_of_mem hq)),
      ←jacobiSym.quadratic_reciprocity_one_mod_four (h4 p hp') hb,mul_one,←pow_two,hj]

theorem impossible_root {T : Bag} (ht : Primes T) (hb : D T%8=5) {z : ℕ}
    (hz : D T ∣ z^2+1) (hs : jacobiSym (z:ℤ) (D T)=jacobiSym (N T:ℤ) (D T)) : False := by
  have ho : Odd (D T) := Nat.odd_iff.mpr (by omega)
  have h4 : ∀ p ∈ T, p%4 = 1 := by
    intro p hp
    have h' := ho
    rw [← splitD hp] at h'
    exact root_prime (ht p hp) (Nat.odd_mul.mp h').2 ((dvdD hp).trans hz)
  have he := hs.trans (own_symbol ht ho h4)
  have ht2 : jacobiSym 2 (D T) = -1 := by
    rw [jacobiSym.at_two ho,ZMod.χ₈_nat_eq_if_mod_eight,hb,Nat.odd_iff.mp ho]
    decide
  have hm : 2*(z:ℤ) ≡ ((z:ℤ)+1)^2 [ZMOD (D T:ℤ)] := by
    rw [Int.modEq_iff_dvd,show ((z:ℤ)+1)^2-2*z=(z:ℤ)^2+1 by ring]
    exact_mod_cast hz
  have hh := jacobiSym.mod_left' (b:=D T) hm
  rw [jacobiSym.mul_left,he,ht2,jacobiSym.pow_left] at hh
  nlinarith only [hh,sq_nonneg (jacobiSym ((z:ℤ)+1) (D T))]

#print axioms impossible_root
end E307.Diff
