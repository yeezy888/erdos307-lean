import RootLines
open Finset
namespace E307.PS.Gate

variable {x y : Bag × Bag} {A B C P Q S : Bag} {p q d H T J : ℕ} {F : Finset (Bag × Bag)}

variable {n a b u v r s L X g y₀ z₀ : ℕ} {i j : ℤ}

/-! Parameters are kept separate, so the count does not require a unique
    choice of the two roots, the allocation of a common factor, or the shifts. -/
abbrev Code := ℕ × ℕ × ℕ × ℤ × ℤ

noncomputable def offsets (L : ℕ) : Finset ℤ := Icc (-(8*(L:ℤ))) (8*(L:ℤ))

noncomputable def codes (L : ℕ) : Finset Code :=
  Icc 1 4 ×ˢ (Icc 1 (2*L) ×ˢ (Icc 1 (2*L) ×ˢ (offsets L ×ˢ offsets L)))

def unpack (z : Code) : Frame :=
  ⟨z.1,z.2.2.1^2,z.2.1^2,z.2.2.2.1,z.2.2.2.2⟩

theorem code_count (hl : 0 < L) : (codes L).card ≤ 2^13*L^4 := by
  have hh : (offsets L).card ≤ 17*L := by rw [offsets,Int.card_Icc]; omega
  simp only [codes,card_product,Nat.card_Icc,Nat.add_sub_cancel]
  calc
    _ ≤ 4*(2*L*(2*L*(17*L*(17*L)))) := by gcongr
    _ = 4624*L^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

theorem valid_code (h₁ : 0 < g) (h₂ : g ≤ 4) (hr : 0 < r) (hs : 0 < s)
    (hr' : r ≤ 2*L) (hs' : s ≤ 2*L) (hi : i.natAbs ≤ 8*L) (hj : j.natAbs ≤ 8*L) :
    (g,r,s,i,j) ∈ codes L := by
  simp only [codes,offsets,mem_product,mem_Icc]
  omega

set_option maxHeartbeats 900000

theorem build_code (hn : Squarefree (a*b)) (hx : a*b ≤ 2^L) (ht : 8*L*(a*b) ≤ T^96)
    (hg : 0 < g) (hg' : g ≤ 4) (hc : g.Coprime (a*b)) (hr : 0 < r) (hs : 0 < s)
    (hw : (a*r+b*s)^2 ≤ 8*L*(a*b)) (he : congr g a b r s) :
    ∃ z ∈ codes L, Limited (unpack z) (64*L) (a.primeFactors,b.primeFactors) T := by
  have hd := Nat.coprime_of_squarefree_mul hn
  obtain ⟨ha,hb⟩ := (Nat.squarefree_mul hd).mp hn
  have pa := Nat.pos_of_ne_zero ha.ne_zero
  have pb := Nat.pos_of_ne_zero hb.ne_zero
  have hA := (Nat.le_mul_of_pos_right _ pb).trans hx
  have hB := (Nat.le_mul_of_pos_left _ pa).trans hx
  have hn' : Squarefree (b*a) := by rwa [mul_comm]
  have hw' : (b*s+a*r)^2 ≤ 8*L*(b*a) := by rw [add_comm,mul_comm b a];exact hw
  have ht' : 8*L*(b*a) ≤ T^96 := by rw [mul_comm b a];exact ht
  obtain ⟨i,hi⟩ := line_lhs hn he
  obtain ⟨j,hj⟩ := line_lhs hn' (congr_swap he)
  obtain ⟨hi',si⟩ := line_small ha hA hg' (right_term pb hw) hi
  obtain ⟨hj',sj⟩ := line_small hb hB hg' (right_term pa hw') hj
  obtain ⟨hu,hv⟩ := coeff_small pa pb hr hs hw
  have ca := (count_factors ha hA).trans (show L ≤ 64*L by omega)
  have cb := (count_factors hb hB).trans (show L ≤ 64*L by omega)
  obtain ⟨ca',cb'⟩ := Nat.coprime_mul_iff_right.mp hc
  refine ⟨(g,r,s,i,j),valid_code hg hg' hr hs hu hv hi' hj',?_,?_,?_⟩
  · refine ⟨factors_prime _,factors_prime _,hg,(show 0 < s^2 from Nat.pow_pos hs),
      (show 0 < r^2 from Nat.pow_pos hr),?_,?_,?_,?_,?_,ca,cb,si,sj⟩
    · simpa only [unpack,factor_decomp ha] using ca'
    · simpa only [unpack,factor_decomp hb] using cb'
    · simpa only [factor_decomp ha,factor_decomp hb] using hd
    · simpa only [unpack,factor_decomp ha,factor_decomp hb,Nat.cast_pow,δ] using hi
    · simpa only [unpack,factor_decomp ha,factor_decomp hb,Nat.cast_pow,δ] using hj
  · exact (factor_decomp ha).le.trans (side_height hr hw ht)
  · exact (factor_decomp hb).le.trans (side_height hs hw' ht')

theorem recover (hn : Repeated L n) (hx : n ≤ 2^L) (ht : 8*L*n ≤ T^96) :
    ∃ z ∈ codes L, ∃ x : Bag × Bag, Limited (unpack z) (64*L) x T ∧ D x.1 * D x.2 = n := by
  obtain ⟨h,y,z,hz,hy,he,hd⟩ := hn
  obtain ⟨g,u,v,hg,hg',hc,hu,hv,hd',eq⟩ := normalize_roots h hz he hd
  obtain ⟨a,b,r,s,rfl,rfl,rfl,hr,hs⟩ := distribute hu hv hd'
  have hw : (a*r+b*s)^2 ≤ 8*L*(a*b) := by
    rw [eq]
    exact (Nat.mul_le_mul hg' hy).trans (le_of_eq (by ring))
  have hh : congr g a b r s := by
    unfold congr
    have m := dvd_mul_of_dvd_right hd (g:ℤ)
    rw [Nat.cast_mul,mul_sub] at m
    have hi : ((a:ℤ)*r+(b:ℤ)*s)^2=(g:ℤ)*y^2 := by exact_mod_cast eq
    rwa [hi]
  obtain ⟨k,hk,hf⟩ := build_code h hx ht hg hg' hc hr hs hw hh
  obtain ⟨ha,hb⟩ := (Nat.squarefree_mul (Nat.coprime_of_squarefree_mul h)).mp h
  exact ⟨k,hk,_,hf,congrArg₂ Nat.mul (factor_decomp ha) (factor_decomp hb)⟩

#print axioms recover
end E307.PS.Gate

