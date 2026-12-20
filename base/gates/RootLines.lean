import Roots
open Finset
namespace E307.PS.Gate

variable {x y : Bag × Bag} {A B C P Q S : Bag} {p q d H T J : ℕ} {F : Finset (Bag × Bag)}

variable {n a b u v r s L X g y₀ z₀ : ℕ} {i j : ℤ}

def congr (g a b r s : ℕ) : Prop :=
  (a:ℤ)*b ∣ ((a:ℤ)*r+(b:ℤ)*s)^2 - (g:ℤ)*δ (a*b)

theorem congr_swap (h : congr g a b r s) : congr g b a s r := by
  unfold congr
  rw [mul_comm (b:ℤ) (a:ℤ),add_comm,mul_comm b a]
  exact h

theorem line_lhs (hn : Squarefree (a*b)) (h : congr g a b r s) :
    ∃ i : ℤ, (g:ℤ)*δ a = (s:ℤ)^2*b + i*a := by
  obtain ⟨w,hw⟩ := h
  rw [derivative_product hn] at hw
  push_cast at hw
  have hc : IsCoprime (a:ℤ) (b:ℤ) := (Nat.coprime_of_squarefree_mul hn).isCoprime
  have hd : (a:ℤ) ∣ ((g:ℤ)*δ a - (s:ℤ)^2*b)*b := by
    refine ⟨(a:ℤ)*r^2+2*(b:ℤ)*r*s-(g:ℤ)*δ b-(b:ℤ)*w,?_⟩
    linear_combination -hw
  obtain ⟨i,hi⟩ := hc.dvd_of_dvd_mul_right hd
  exact ⟨i,by linarith⟩

theorem coeff_small (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hs : 0 < s)
    (hw : (a*r+b*s)^2 ≤ 8*L*(a*b)) : r ≤ 2*L ∧ s ≤ 2*L := by
  have tmp : 4*(a*b)*(r*s) ≤ (a*r+b*s)^2 := by
    have he : 0 ≤ ((a:ℤ)*r-(b:ℤ)*s)^2 := sq_nonneg _
    have hh : (4:ℤ)*(a*b)*(r*s) ≤ ((a:ℤ)*r+(b:ℤ)*s)^2 := by
      linarith
    exact_mod_cast hh
  have h₀ : r*s ≤ 2*L := Nat.le_of_mul_le_mul_left
    ((tmp.trans hw).trans (le_of_eq (show 8*L*(a*b)=4*(a*b)*(2*L) by ring))) (by positivity)
  exact ⟨(Nat.le_mul_of_pos_right _ hs).trans h₀,(Nat.le_mul_of_pos_left _ hr).trans h₀⟩

theorem right_term (hb : 0 < b) (hw : (a*r+b*s)^2 ≤ 8*L*(a*b)) :
    s^2*b ≤ 8*L*a := by
  apply Nat.le_of_mul_le_mul_right _ hb
  calc
    _ = (b*s)^2 := by ring
    _ ≤ (a*r+b*s)^2 := Nat.pow_le_pow_left (Nat.le_add_left _ _) _
    _ ≤ 8*L*(a*b) := hw
    _ = _ := by ring

theorem side_height (hr : 0 < r) (hw : (a*r+b*s)^2 ≤ 8*L*(a*b))
    (ht : 8*L*(a*b) ≤ T^96) : a ≤ T^48 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [←pow_mul,show 48*2=96 by rfl]
  have hh := (Nat.le_mul_of_pos_right a hr).trans (Nat.le_add_right (a*r) (b*s))
  exact (Nat.pow_le_pow_left hh _).trans (hw.trans ht)

theorem count_factors (ha : Squarefree a) (hx : a ≤ 2^L) : a.primeFactors.card ≤ L :=
  card_pow (factors_prime _) ((factor_decomp ha).le.trans hx)

theorem small_delta (ha : Squarefree a) (hx : a ≤ 2^L) : δ a ≤ L*a := by
  have hb := n_small (factors_prime a) (factor_decomp ha).le
  exact hb.trans (Nat.mul_le_mul_right a (count_factors ha hx))

theorem line_small (ha : Squarefree a) (hx : a ≤ 2^L)
    (hg : g ≤ 4) (hs : s^2*b ≤ 8*L*a)
    (he : (g:ℤ)*δ a = (s:ℤ)^2*b + i*a) :
    i.natAbs ≤ 8*L ∧ 2*(g:ℚ)*slopeR g i a.primeFactors ≤ ((64*L:ℕ):ℚ) := by
  have h₁ : g*δ a ≤ 8*L*a := by
    rw [mul_assoc]
    exact Nat.mul_le_mul (by omega) (small_delta ha hx)
  have h₂ : (g:ℤ)*δ a ≤ 8*(L:ℤ)*a := by exact_mod_cast h₁
  have h₃ : (s:ℤ)^2*b ≤ 8*(L:ℤ)*a := by exact_mod_cast hs
  have h₄ : (0:ℤ) ≤ (s:ℤ)^2*b := by positivity
  have h₅ : (0:ℤ) ≤ (g:ℤ)*δ a := by positivity
  have hp : 0 < a := Nat.pos_of_ne_zero ha.ne_zero
  constructor
  · have ha' : 0 < (a:ℤ) := by exact_mod_cast hp
    have hu : i ≤ 8*(L:ℤ) := le_of_mul_le_mul_right (by linarith) ha'
    have hl : -(8*(L:ℤ)) ≤ i := le_of_mul_le_mul_right (by linarith) ha'
    omega
  · have eq : (g:ℚ)*δ a = (s:ℚ)^2*b + (i:ℚ)*a := by exact_mod_cast he
    have hh := ratio (factors_prime a)
    rw [factor_decomp ha] at hh
    have ht : (a:ℚ)*slopeR g i a.primeFactors = (s:ℚ)^2*b := by
      unfold δ at eq
      rw [← hh] at eq
      unfold slopeR
      linarith
    have hq : (s:ℚ)^2*b ≤ 8*(L:ℚ)*a := by exact_mod_cast hs
    have hq' : (g:ℚ) ≤ 4 := by exact_mod_cast hg
    apply le_of_mul_le_mul_left _ (show 0 < (a:ℚ) by exact_mod_cast hp)
    push_cast
    calc
      _ = 2*(g:ℚ)*((s:ℚ)^2*b) := by rw [←ht];ring
      _ ≤ 2*4*(8*(L:ℚ)*a) := mul_le_mul (mul_le_mul_of_nonneg_left hq' (by norm_num)) hq (by positivity) (by norm_num)
      _ = _ := by ring

#print axioms line_lhs
#print axioms line_small
end E307.PS.Gate

