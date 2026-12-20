import Power
import Mathlib.Tactic.LinearCombination
open Finset
namespace E307.PS.Gate

variable {x y : Bag × Bag} {A B C P Q S : Bag} {p q d H T J : ℕ} {F : Finset (Bag × Bag)}

/-!
Positive integral multipliers u,v and arbitrary signed shifts i,j.
The input height J controls the cost of the real and p-adic rescalings.
-/
structure Frame where
  g : ℕ
  u : ℕ
  v : ℕ
  i : ℤ
  j : ℤ

def Frame.flip (k : Frame) : Frame := ⟨k.g,k.v,k.u,k.j,k.i⟩

variable {k : Frame}

def slopeR (g : ℕ) (i : ℤ) (A : Bag) : ℚ := (g:ℚ)*mass A - i

structure Data (k : Frame) (J : ℕ) (x : Bag × Bag) : Prop where
  gpos : 0 < k.g
  upos : 0 < k.u
  vpos : 0 < k.v
  unit₁ : k.g.Coprime (D x.1)
  unit₂ : k.g.Coprime (D x.2)
  cop : (D x.1).Coprime (D x.2)
  lhs : (k.g:ℤ)*N x.1 = (k.u:ℤ)*D x.2 + k.i*D x.1
  rhs : (k.g:ℤ)*N x.2 = (k.v:ℤ)*D x.1 + k.j*D x.2
  card₁ : x.1.card ≤ J
  card₂ : x.2.card ≤ J
  scale₁ : 2*(k.g:ℚ)*slopeR k.g k.i x.1 ≤ J
  scale₂ : 2*(k.g:ℚ)*slopeR k.g k.j x.2 ≤ J

def Good (k : Frame) (J : ℕ) (x : Bag × Bag) :=
  Primes x.1 ∧ Primes x.2 ∧ Data k J x

theorem Good.flip (hx : Good k J x) : Good k.flip J x.swap := by
  let h := hx.2.2
  exact ⟨hx.2.1,hx.1,h.gpos,h.vpos,h.upos,h.unit₂,h.unit₁,h.cop.symm,
    h.rhs,h.lhs,h.card₂,h.card₁,h.scale₂,h.scale₁⟩

theorem point_inj (hx : Good k J x) (hy : Good k J y) (h : D x.1 = D y.1) : x = y := by
  have he := d_inj hx.1 hy.1 h
  have hh := hx.2.2.lhs
  rw [he,hy.2.2.lhs] at hh
  have h' : (k.u:ℤ) ≠ 0 := by exact_mod_cast hx.2.2.upos.ne'
  have he' : D x.2 = D y.2 := by
    exact_mod_cast (mul_left_cancel₀ h' (add_right_cancel hh)).symm
  exact Prod.ext he (d_inj hx.2.1 hy.2.1 he')

theorem cop_d (hx : Good k J x) (hs : S ⊆ x.2) : (D x.1).Coprime (D S) := by
  have h := hx.2.2.cop
  rw [split_prod hs] at h
  exact (Nat.coprime_mul_iff_right.mp h).1

def center (k : Frame) (d : ℕ) : ZMod (d^2) :=
  ((k.g:ZMod (d^2))^2)⁻¹ * ((k.g:ZMod (d^2))*k.i + k.u*k.v * target d)

set_option maxHeartbeats 800000

theorem local_eq (hx : Good k J x) (hs : S ⊆ x.2) :
    residue (D S) x.1 = center k (D S) := by
  have hS := hx.2.1.sub hs
  have hu := cop_d hx hs
  have hg := hx.2.2.unit₂
  rw [split_prod hs] at hg
  have hg' := (Nat.coprime_mul_iff_right.mp hg).1
  have hsum :
      (N S:ℤ)*((k.g:ℤ)^2 * N x.1 - (k.g:ℤ)*k.i*D x.1)
       = (k.u:ℤ)*k.v*D S*D x.1 +
        ((D S)^2:ℕ)*((k.u:ℤ)*k.j*D (x.2 \ S) - (k.u:ℤ)*k.g*N (x.2 \ S)) := by
    have h₁ := hx.2.2.lhs
    have h₂ := hx.2.2.rhs
    rw [split_prod hs, Nat.cast_mul] at h₁
    rw [n_union hx.2.1 hs,split_prod hs] at h₂
    push_cast at h₂ ⊢
    linear_combination (k.g:ℤ)*N S*h₁ + (k.u:ℤ)*D S*h₂
  have h₀ : (N S:ZMod (D S^2)) * ((k.g:ZMod (D S^2))^2 * N x.1 - (k.g:ZMod (D S^2))*k.i*D x.1)
      = (k.u:ZMod (D S^2))*k.v*D S*D x.1 := by
    have hr := congrArg (fun n : ℤ => (n : ZMod (D S^2))) hsum
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_natCast,
      ZMod.natCast_self,zero_mul,add_zero] using hr
  have h₁ := ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr
    ((reduced hS).symm.pow_right 2))
  have h₂ := ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr (hu.pow_right 2))
  have h₃ := ((ZMod.isUnit_iff_coprime _ _).mpr (hg'.pow_right 2)).pow 2
  rw [center,target,show (D S).primeFactors = S from Nat.primeFactors_prod hS,residue]
  apply h₃.mul_right_inj.mp
  rw [←mul_assoc _ (((k.g:ZMod (D S^2))^2)⁻¹), ZMod.mul_inv_of_unit _ h₃,one_mul]
  calc
    _ = (k.g:ZMod (D S^2))*k.i + ((N S:ZMod (D S^2))⁻¹ * N S) *
        ((k.g:ZMod (D S^2))^2 * N x.1 - (k.g:ZMod (D S^2))*k.i*D x.1) *
        (D x.1:ZMod (D S^2))⁻¹ := by
          rw [h₁,one_mul,sub_mul,mul_assoc (↑k.g * ↑k.i : ZMod (D S^2)),h₂]
          ring
    _ = _ := by
      rw [mul_assoc (N S:ZMod (D S^2))⁻¹ (N S:ZMod (D S^2)),h₀]
      rw [mul_assoc (N S:ZMod (D S^2))⁻¹,mul_assoc ((k.u:ZMod (D S^2))*k.v*D S),h₂]
      ring

#print axioms local_eq
end E307.PS.Gate

