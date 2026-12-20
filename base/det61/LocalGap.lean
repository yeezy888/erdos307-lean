import Period
open Finset
namespace E307.Det

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 4096

lemma strict_square {a b : ℕ} (h : a*a < b*b) : a < b := by
  by_contra! h'
  exact (not_le.mpr h) (Nat.mul_le_mul h' h')

lemma root_mono {a b : ℕ} (h : a*a ≤ b*b) : a ≤ b := by
  by_contra! h'
  exact (not_lt.mpr h) (by nlinarith only [h'])

theorem box_sound {C U X T : ℕ} (h : box C U X T = true) :
    0 < C ∧ C ≤ 10^114 ∧ 4*C*C ≤ U*U ∧ quad C U ≤ 4*C*(4*C) ∧
    0 < X ∧ X*X ≤ quad C U ∧ quad C U < (X+1)*(X+1) ∧
    quad C U+4*C*limit < (X+T)*(X+T) := by
  simpa only [box,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,and_assoc] using h

theorem no_small_root {C U X T u v r z K : ℕ}
    (hb : box C U X T = true) (hl : lattice C U X T u v r = true)
    (he : (X+z)*(X+z) = quad C U + 4*C*K) : limit < K := by
  obtain ⟨hc,_,_,hd,_,_,_,hT⟩ := box_sound hb
  by_contra! h
  have hz : z ≤ T := by
    have ht := strict_square (he.trans_lt
      (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _) hT))
    omega
  apply poly_sound (M := 4*C) (f := X*X+4*C*(4*C)-quad C U) (e := 2*X)
    (u := u) (v := v) (r := r) (by omega) hl hz
  have hh : quad C U ≤ X*X+4*C*(4*C) := by omega
  have hw := Nat.sub_add_cancel hh
  exact ⟨4*C+K,by nlinarith only [he,hw]⟩

theorem small_rectangle {C U X T g z K : ℕ} (hb : box C U X T = true)
    (h : limit < K) (hk : g*K ≤ lengthBound C)
    (he : (X+z)*(X+z) = quad C U + 4*C*K) :
    g ≤ maxFactor C ∧ g*z ≤ maxError C X := by
  obtain ⟨_,_,_,_,hx,_,hd,_⟩ := box_sound hb
  have hg : g ≤ maxFactor C :=
    (Nat.le_div_iff_mul_le (by decide : 0 < limit)).mpr ((Nat.mul_le_mul_left g h.le).trans hk)
  refine ⟨hg,?_⟩
  have h₁ : X*z ≤ X+2*C*K := by
    nlinarith only [hd,he,Nat.zero_le (z*z)]
  have h₂ : X*(g*z) ≤ X*g + 2*C*lengthBound C := by
    nlinarith only [Nat.mul_le_mul_left g h₁,Nat.mul_le_mul_left (2*C) hk]
  have h₃ : g*z-g ≤ 2*C*lengthBound C/X := by
    apply (Nat.le_div_iff_mul_le hx).mpr
    rw [mul_comm, Nat.mul_sub]
    omega
  unfold maxError
  omega

theorem no_small_factor {C U X T u v r w₁ v₁ w₂ v₂ K t g y : ℕ}
    (h : test C U X T u v r w₁ v₁ w₂ v₂ = true)
    (ht : t*t+4*C*C = U*U + 4*C*K) (hg : 0 < g) (hd : g ∣ C)
    (hr : g*(U+t) = 2*C*y ∨ g*U = 2*C*y+g*t) :
    C ≤ 10^114 ∧ limit < K ∧ lengthBound C < g*K := by
  simp only [test,Bool.and_eq_true] at h
  obtain ⟨⟨⟨hb,hl⟩,hp⟩,hm⟩ := h
  obtain ⟨hc,hu,hq,_,_,hx,_,_⟩ := box_sound hb
  have he : t*t = quad C U + 4*C*K := by unfold quad; omega
  have htx : X ≤ t := root_mono (hx.trans (by omega))
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le htx
  have hK := no_small_root hb hl he
  refine ⟨hu,hK,?_⟩
  by_contra! hk
  obtain ⟨hG,hE⟩ := small_rectangle hb hK hk he
  rcases hr with hr | hr
  · apply row_sound hc hp hg hG hd (y := y)
    rw [← hr, show g*(U+(X+z))=g*(U+X)+g*z by ring]
    unfold err
    omega
  · apply row_sound hc hm hg hG hd (y := y)
    rw [Nat.mul_sub,hr,mul_add g X z]
    unfold err
    omega

end E307.Det

