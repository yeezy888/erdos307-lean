import Incidence

open Finset
namespace E307.PS

variable {x y : Bag × Bag} {A B C P Q S : Bag} {p q d H T J : ℕ}
  {F : Finset (Bag × Bag)}

def Sol (x : Bag × Bag) := Primes x.1 ∧ Primes x.2 ∧ mass x.1 * mass x.2 = 1

theorem Sol.flip (hx : Sol x) : Sol x.swap :=
  ⟨hx.2.1,hx.1, (mul_comm _ _).trans hx.2.2⟩

theorem sol_inj (hx : Sol x) (hy : Sol y) (h : D x.1 = D y.1) : x = y := by
  have he := d_inj hx.1 hy.1 h
  have he' : D x.2 = D y.2 := by
    rw [exchange hx.1 hx.2.1 hx.2.2, exchange hy.1 hy.2.1 hy.2.2,he]
  exact Prod.ext he (d_inj hx.2.1 hy.2.1 he')

theorem sol_inj' (hx : Sol x) (hy : Sol y) (h : D x.2 = D y.2) : x = y := by
  exact Prod.swap_injective (sol_inj hx.flip hy.flip h)

theorem split_prod (hs : A ⊆ P) : D P = D A * D (P \ A) := by
  exact (mul_comm _ _ |>.trans (Finset.prod_sdiff hs (f := fun i => i))).symm

theorem n_union (hp : Primes P) (hs : A ⊆ P) :
    N P = N A * D (P \ A) + N (P \ A) * D A := by
  have eq : (N P:ℚ) = (N A:ℚ) * D (P \ A) + (N (P \ A):ℚ) * D A := by
    rw [← ratio hp,← ratio (hp.sub hs),← ratio (hp.sub sdiff_subset),split_prod hs,
      Nat.cast_mul]
    have hm : mass (P \ A) + mass A = mass P := Finset.sum_sdiff hs
    rw [← hm]
    ring
  exact_mod_cast eq

theorem other_unit (hx : Sol x) (hs : S ⊆ x.2) : (D x.1).Coprime (D S) := by
  have h := reduced hx.1
  rw [← exchange hx.1 hx.2.1 hx.2.2,split_prod hs] at h
  exact (Nat.coprime_mul_iff_right.mp h).1

def target (d : ℕ) : ZMod (d^2) :=
  (d : ZMod (d^2)) * (N d.primeFactors : ZMod (d^2))⁻¹

/-- A common divisor of the second product fixes a logarithmic derivative
    modulo its square. This proof avoids choosing CRT representatives. -/
theorem prescribed (hx : Sol x) (hs : S ⊆ x.2) :
    residue (D S) x.1 = target (D S) := by
  have hS := hx.2.1.sub hs
  have hu := other_unit hx hs
  have hsum : N S * N x.1 + (D S)^2 * N (x.2 \ S) = D S * D x.1 := by
    rw [← exchange hx.1 hx.2.1 hx.2.2,exchange hx.2.1 hx.1 hx.flip.2.2,
      n_union hx.2.1 hs,split_prod hs]
    ring
  have h₀ : (N S:ZMod (D S^2)) * N x.1 = (D S:ZMod (D S^2))*D x.1 := by
    have hr := congrArg (fun n : ℕ => (n : ZMod (D S^2))) hsum
    simpa only [Nat.cast_add,Nat.cast_mul, ZMod.natCast_self,zero_mul,add_zero] using hr
  have h₁ := ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr
    ((reduced hS).symm.pow_right 2))
  have h₂ := ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr (hu.pow_right 2))
  rw [target,show (D S).primeFactors = S from Nat.primeFactors_prod hS,residue]
  calc
    _ = ((N S:ZMod (D S^2))⁻¹ * N S) * (N x.1 * (D x.1:ZMod (D S^2))⁻¹) := by
      rw [h₁,one_mul]
    _ = (N S:ZMod (D S^2))⁻¹ * ((N S:ZMod (D S^2))*N x.1) * (D x.1:ZMod (D S^2))⁻¹ := by ring
    _ = _ := by
      rw [h₀]
      calc
        _ = ((D S:ZMod (D S^2)) * (N S:ZMod (D S^2))⁻¹) *
          ((D x.1:ZMod (D S^2))*(D x.1:ZMod (D S^2))⁻¹) := by ring
        _ = _ := by rw [h₂,mul_one]

theorem res_split (hp : Primes P) (ha : A ⊆ P) (hd : (D P).Coprime d) :
    residue d P = residue d A + residue d (P \ A) := by
  have hd' := hd
  rw [split_prod ha] at hd'
  obtain ⟨hu,hv⟩ := Nat.coprime_mul_iff_left.mp hd'
  apply ((ZMod.isUnit_iff_coprime _ _).mpr (hd.pow_right 2)).mul_left_inj.mp
  rw [res_mul hd, n_union hp ha,split_prod ha,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_mul,add_mul]
  rw [← mul_assoc,res_mul hu,mul_comm (D A:ZMod (d^2)) (D (P \ A):ZMod (d^2)),
      ← mul_assoc (residue d (P \ A)),res_mul hv]

end E307.PS

