import Split13

/-! A small subproduct in the twelve-prime block. -/
namespace E307.Level13
open Finset
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

theorem dropOne {S : Bag} {k : ℕ} (_hp : Primes S) (hc : S.card = k+1) :
    ∃ x ∈ S, (S.erase x).card = k ∧ (∀ y ∈ S, x ≤ y) := by
  have hn : S.Nonempty := card_pos.mp (by omega)
  exact ⟨S.min' hn,min'_mem _ _, by rw [card_erase_of_mem (min'_mem S hn),hc]; omega,
    fun _ hy => min'_le _ _ hy⟩


theorem rect {v w a b k : ℚ} (hv : 0 < v) (hw : 0 < w) (hb : 0 < b)
    (h : a/b < 1/v + 9/w) (ha : b < a*v) (he : 9*b*v^2 ≤ k*(a*v-b)) :
    v*w ≤ k := by
  have ht : (a*v-b)*w < 9*b*v := by
    field_simp at h
    linarith
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ha)
  nlinarith only [mul_lt_mul_of_pos_right ht hv,he]

theorem front_product {u v w : ℚ} (hu : 3 ≤ u) (h4 : u=3 ∨ 5 ≤ u)
    (hv : u+1 ≤ v) (hw : v ≤ w) (hcap : w ≤ 796)
    (h : 925/1000 < 1/2 + 1/u + 1/v + 9/w) : 2*u*v*w ≤ 72000 := by
  have u0 : 0 < u := by linarith
  have v0 : 0 < v := by linarith
  have w0 : 0 < w := by linarith
  have iv9 : 9/w = 9*(1/w) := by ring
  have iv := one_div_le_one_div_of_le v0 hw
  have iu := one_div_le_one_div_of_le u0 (by linarith : u ≤ v)
  have ub : u < 26 := by
    by_contra! hu'
    have h' := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<26) hu'
    linarith
  rcases h4 with he|he
  · subst u
    by_cases hv' : v ≤ 13
    · nlinarith only [mul_le_mul hv' hcap w0.le (by norm_num)]
    have vb : v ≤ 110 := by
      by_contra! he
      have h' := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<110) he.le
      linarith
    have r := rect (a:=11) (b:=120) (k:=12000) v0 w0 (by norm_num) (by linarith)
      (by linarith) (by nlinarith [mul_nonneg (show 0≤v-13 by linarith) (sub_nonneg.mpr vb)])
    linarith
  · by_cases h7 : u ≤ 7
    · have hu' := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<5) he
      have vb : v ≤ 45 := by
        by_contra! he'
        have h' := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<45) he'.le
        linarith
      have r := rect (a:=9) (b:=40) (k:=5000) v0 w0 (by norm_num) (by linarith)
        (by linarith) (by nlinarith [mul_nonneg (show 0≤v-6 by linarith) (sub_nonneg.mpr vb)])
      nlinarith only [mul_le_mul h7 r (mul_pos v0 w0).le (by norm_num)]
    · have hu' := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<7) (by linarith : 7≤u)
      have vb : v ≤ 36 := by
        by_contra! he'
        have h' := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<36) he'.le
        linarith
      have r := rect (a:=79) (b:=280) (k:=1370) v0 w0 (by norm_num) (by linarith)
        (by linarith) (by nlinarith [mul_nonneg (show 0≤v-8 by linarith) (sub_nonneg.mpr vb)])
      nlinarith only [mul_le_mul ub.le r (mul_pos v0 w0).le (by norm_num)]

theorem splitblock {G : Bag} (hg : Primes G) (hc : G.card = 12)
    (h2 : 2 ∈ G) (hu : ∀ p ∈ G, p < 797) (hl : 925/1000 < mass G) :
    ∃ T ⊆ G, T.card = 8 ∧ D (G \ T) ≤ 72000 := by
  let F := G.erase 2
  have hf : Primes F := hg.sub (erase_subset _ _)
  have cf : F.card = 11 := by unfold F; rw [card_erase_of_mem h2,hc]
  obtain ⟨x,hx,cx,mx⟩ := dropOne hf cf
  let R := F.erase x
  have hr : Primes R := hf.sub (erase_subset _ _)
  obtain ⟨y,hy,cy,my⟩ := dropOne hr cx
  let S := R.erase y
  have hs : Primes S := hr.sub (erase_subset _ _)
  obtain ⟨w,hw,cw,mw⟩ := dropOne hs cy
  have hx3 : 3 ≤ x := by
    have h0 := (hf x hx).two_le
    have h1 := (mem_erase.mp hx).1
    omega
  have hxy : x < y :=
    lt_of_le_of_ne (mx y (mem_erase.mp hy).2) (mem_erase.mp hy).1.symm
  let T := S.erase w
  have sub : T ⊆ G := (erase_subset w S).trans ((erase_subset y R).trans
    ((erase_subset x F).trans (erase_subset 2 G)))
  have hu' : w ≤ 796 := Nat.le_of_lt_succ (hu w
    (mem_erase.mp (mem_erase.mp (mem_erase.mp hw).2).2).2)
  have h4 : x=3 ∨ 5≤x := by
    have hn : x ≠ 4 := by
      intro hh
      have hp := hf x hx
      rw [hh] at hp
      exact (by decide : ¬Nat.Prime 4) hp
    omega
  have hyw := my w (mem_erase.mp hw).2
  have ub : mass S ≤ 9*(1/(w:ℚ)) := by
    have v := tail (A:=S) (b:=w) (hs w hw).pos mw
    rw [cy] at v
    norm_num at v
    simpa only [one_div] using v
  have h1 : mass F + 1/(2:ℚ) = mass G := by simpa [F] using splitMass h2
  have h2' : mass R + 1/(x:ℚ) = mass F := splitMass hx
  have h3 : mass S + 1/(y:ℚ) = mass R := splitMass hy
  have hp := front_product (u:=(x:ℚ)) (v:=(y:ℚ)) (w:=(w:ℚ))
    (by exact_mod_cast hx3) (by exact_mod_cast h4)
    (by exact_mod_cast (Nat.succ_le_of_lt hxy)) (by exact_mod_cast hyw)
    (by exact_mod_cast hu') (by linarith only [hl,h1,h2',h3,ub,show (9:ℚ)/w = 9*(1/w) by ring])
  have hp' : 2*x*y*w ≤ 72000 := by exact_mod_cast hp
  have ht : D (G \ T) * D T = D G := prod_sdiff sub
  have he : D G = D T * w * y * x * 2 := by
    rw [← splitD h2, ← splitD hx, ← splitD hy, ← splitD hw]
  refine ⟨T,sub,cw,?_⟩
  apply le_of_mul_le_mul_right _ (posD (hg.sub sub))
  rw [ht,he]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_left (D T) hp'

end E307.Level13

