import Cross

open Finset
namespace E307.PS

variable {A B S : Bag} {s t : Finset Bag} {c : ℤ}
  {p q : Aux} {U V T J R K z : ℕ} {P : Finset Aux}


/-- The bilinearized value of n' + c*n at n = D(A)D(B) for disjoint A,B. -/
def value (c : ℤ) (A B : Bag) : ℤ :=
  (N A : ℤ)*D B + (N B : ℤ)*D A + c*D A*D B

def negLabel (p q : Aux) (c : ℤ) (B : Bag) :=
  (-(c:ZMod p.val)-slope p B, -(c:ZMod q.val)-slope q B)

def testSymbol (p : Aux) (c : ℤ) (A B : Bag) : ℤ :=
  chi p (D A)*chi p (D B)*chi p (slope p A - (-(c:ZMod p.val)-slope p B))

theorem test_correct (h : value c A B = (z:ℤ)^2) :
    testSymbol p c A B = if p.val ∣ D A*D B*z then 0 else 1 := by
  by_cases ha : (D A : ZMod p.val) = 0
  · rw [testSymbol,chi,ha,quadraticChar_zero,zero_mul,zero_mul,
      if_pos (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((ZMod.natCast_eq_zero_iff _ _).mp ha) _) _)]
  by_cases hb : (D B : ZMod p.val) = 0
  · unfold testSymbol chi
    rw [hb,quadraticChar_zero,mul_zero,zero_mul,if_pos
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((ZMod.natCast_eq_zero_iff _ _).mp hb) _) _)]
  have he : (D A:ZMod p.val)*D B*(slope p A - (-(c:ZMod p.val)-slope p B)) =
      (z:ZMod p.val)^2 := by
    have hh := congrArg (fun n : ℤ => (n : ZMod p.val)) h
    unfold value at hh
    simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_pow] at hh
    rw [← hh,slope,slope]
    field_simp
    ring
  unfold testSymbol chi
  rw [←map_mul,←map_mul,he]
  simp only [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,mul_eq_zero,ha,hb,false_or]
  split
  · rename_i hz; rw [hz,zero_pow (by decide : 2 ≠ 0),quadraticChar_zero]
  · exact quadraticChar_sq_one' (by assumption)

theorem neg_collision (s : Finset Bag) (p q : Aux) (c : ℤ) :
    coincidences s (negLabel p q c) = coincidences s (label p q) := by
  simp only [coincidences,negLabel,label,Prod.mk.injEq,sub_right_inj]

theorem cross_test (hp : p.val ≤ R) (hq : q.val ≤ R)
    (s t : Finset Bag) (c U V : ℤ) :
    2*U*V*(∑ A ∈ s, ∑ B ∈ t, testSymbol p c A B * testSymbol q c A B)
    ≤ R*(V^2*coincidences s (label p q) + U^2*coincidences t (label p q)) := by
  let w := fun A : Bag => chi p (D A) * chi q (D A)
  have hnorm : ∀ A, |w A| ≤ 1 := fun _ => unit_mul (chi_le _ _) (chi_le _ _)
  have hp' : ringChar (ZMod p.val) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact p.property.2
  have hq' : ringChar (ZMod q.val) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact q.property.2
  have hR : 0 < (R:ℤ) := by exact_mod_cast p.property.1.pos.trans_le hp
  have h := cross_count hp' hq' s t (label p q) (negLabel p q c) hnorm hR (by
    rw [ZMod.card,ZMod.card,sq]
    exact_mod_cast Nat.mul_le_mul hp hq) U V
  rw [neg_collision] at h
  apply le_trans _ h
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
  simp only [w,testSymbol,chi,charPair,label,negLabel]
  ring

def layerTest (P : Finset Aux) (c : ℤ) (x : Bag × Bag) :=
    ∑ p ∈ P, testSymbol p c x.1 x.2

theorem cross_moment (hs : Few s P K) (ht : Few t P K)
    (hp : ∀ p ∈ P, p.val ≤ R) (c U V : ℤ) :
    2*U*V*(∑ x ∈ s ×ˢ t, (layerTest P c x)^2) ≤
    R*(V^2*(s.card*P.card^2+(s.card:ℤ)^2*K^2) +
       U^2*(t.card*P.card^2+(t.card:ℤ)^2*K^2)) := by
  have hsq (x : Bag × Bag) : (layerTest P c x)^2 =
      ∑ i ∈ P ×ˢ P, testSymbol i.1 c x.1 x.2 * testSymbol i.2 c x.1 x.2 := by
    rw [layerTest,sq,sum_product,sum_mul]; simp only [mul_sum]
  simp only [hsq]
  rw [sum_comm,mul_sum]
  have bb := add_le_add
    (mul_le_mul_of_nonneg_left (sum_coincidences hs) (sq_nonneg V))
    (mul_le_mul_of_nonneg_left (sum_coincidences ht) (sq_nonneg U))
  apply le_trans _ (mul_le_mul_of_nonneg_left bb (Int.natCast_nonneg R))
  rw [mul_sum,mul_sum,←sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [sum_product]
  exact cross_test (hp _ (mem_product.mp hi).1) (hp _ (mem_product.mp hi).2) s t c U V

end E307.PS

