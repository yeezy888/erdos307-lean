import Gap13

/-! A short signed Euclidean row separates a proposed rational from the computed root. -/
namespace E307.Level13
open Finset
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096


/-- A positive remainder with primitive coefficients. -/
structure Row (X c d r W : ℤ) : Prop where
  repr : r = c*2^247 + d*X
  bez : ∃ i j : ℤ, c*i+d*j=1
  den : -(2^160) ≤ d*W ∧ d*W ≤ 2^160
  w : 2^31 ≤ W
  size : 2^87*W ≤ r ∧ r < 2^161

theorem separates {X c d r W m u : ℤ} (h : Row X c d r W) (hm : 0 < m)
    (hm' : m < 2^85) (he : 0 ≤ u*2^247-m*X) (he' : u*2^247-m*X < 2^86*W) : False := by
  let E := u*2^247-m*X
  have e : 0 ≤ E := he
  have e' : E < 2^86*W := he'
  have eq : (m*c+d*u)*2^247 = m*r+d*E := by unfold E; rw [h.repr]; ring
  have r0 : 0 < r := by linarith only [h.size.1,h.w]
  have mr := mul_pos hm r0
  have mr' : m*r < 2^246 := by
    have hc := mul_lt_mul_of_pos_right hm' r0
    linarith only [hc,h.size.2]
  have lo : -(2^246) ≤ d*E := by
    by_cases hd : 0 ≤ d
    · linarith only [mul_nonneg hd e]
    · linarith only [h.den.1,mul_le_mul_of_nonpos_left e'.le (le_of_not_ge hd)]
  have hi : d*E ≤ 2^246 := by
    by_cases hd : 0 ≤ d
    · linarith only [h.den.2,mul_le_mul_of_nonneg_left e'.le hd]
    · linarith only [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hd) e]
  have hz : m*c+d*u=0 := by
    by_cases ht : m*c+d*u=0
    · exact ht
    rcases lt_or_gt_of_ne ht with hl | hg
    · have : m*c+d*u ≤ -1 := by omega
      linarith only [this,eq,lo,e',mr]
    · have : 1 ≤ m*c+d*u := by omega
      linarith only [this,eq,hi,e',mr']
  obtain ⟨i,j,hb⟩ := h.bez
  let w := m*j-u*i
  have hw : m=d*w := by
    calc
      _ = m*(c*i+d*j) - (m*c+d*u)*i := by rw [hb,hz]; ring
      _ = _ := by unfold w; ring
  have hw' : u= -c*w := by
    calc
      _ = u*(c*i+d*j) - (m*c+d*u)*j := by rw [hb,hz]; ring
      _ = _ := by unfold w; ring
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0,mul_zero] at hw
    exact hm.ne' hw
  have hwE : E = -w*r := by
    change u*2^247-m*X = _
    rw [hw,hw',h.repr]
    ring
  rcases lt_or_gt_of_ne hw0 with hl | hr
  · have h1 : 1 ≤ -w := by omega
    have h2 := mul_le_mul_of_nonneg_right h1 r0.le
    linarith only [h2,hwE,h.size.1,e',h.w]
  · have h1 := mul_pos hr r0
    linarith only [h1,hwE,e]

/-- The integer square root used by the support test is bracketed, not assumed exact. -/
structure Bracket (F : Bag) (V Y : ℕ) : Prop where
  lower : 2^247 + 2^178 ≤ V
  floor : (V:ℚ) ≤ 2^246 * mass F ∧ 2^246 * mass F < V + (60:ℚ)
  sq : Y^2 + 2^494 ≤ V^2 ∧ V^2 < (Y+1)^2 + 2^494

theorem root_err {v y s t w : ℚ} (hv : 2^247 + 2^178 ≤ v)
    (hy : 0 ≤ y) (ht : 0 ≤ t)
    (h1 : y^2 + 2^494 ≤ v^2) (h2 : v^2 < (y+1)^2 + 2^494)
    (hs : v ≤ s) (hs' : s < v+2^30) (hu : s < 3*2^246)
    (hw : 2^31 ≤ w) (hyw : 2^278 ≤ y*w)
    (hts : t^2 + 2^494 = s^2) :
    0 ≤ (s+t)-(v+y) ∧ (s+t)-(v+y) < 2*w := by
  have hv0 : 0 < v := by linarith only [hv]
  have hsq := mul_self_le_mul_self hv0.le hs
  have hyt : y ≤ t := by
    by_contra! h
    nlinarith only [h1,hts,hsq,mul_pos (sub_pos.mpr h) (show 0 < y+t by linarith)]
  have ht' : t < s := by
    by_contra! h
    have h3 := mul_self_le_mul_self (hv0.le.trans hs) h
    linarith only [hts,h3]
  have hsmall : s^2-v^2 < 6*2^276 := by
    have h3 := mul_lt_mul_of_pos_right (show s-v < 2^30 by linarith) (show 0 < s+v by linarith)
    nlinarith only [h3,hs,hu]
  have ht0 : t-y < w := by
    by_contra! h
    have h4 := mul_le_mul_of_nonneg_right h (show 0 ≤ t+y by linarith)
    have h5 := mul_le_mul_of_nonneg_right hyt (show 0 ≤ w by linarith)
    nlinarith only [h4,h5,hts,hsmall,h2,hyw,hyt,hu,ht']
  constructor <;> linarith only [hs,hs',ht0,hyt,hw]


theorem no_approx {F : Bag} {V Y : ℕ} {c d r W : ℤ}
    (h : Bracket F V Y) (hr : Row ((V:ℤ)+Y-2^247) c d r W)
    (hw : 2^278 ≤ (Y:ℤ)*W) : ¬Approx60 F := by
  rintro ⟨hp,hc,_,_,m,n,hm,hmn,hmax,δ,hδ,hδ',eq⟩
  let s : ℚ := 2^246 * ((n:ℚ)/m+(m:ℚ)/n)
  let t : ℚ := 2^246 * ((n:ℚ)/m-(m:ℚ)/n)
  have h0 : (0:ℚ) < m := by exact_mod_cast hm
  have h1 : (m:ℚ) < n := by exact_mod_cast hmn
  have h2 := h0.trans h1
  have h3 : (m:ℚ) < 2^85 := by exact_mod_cast hmn.trans hmax
  have hs : s = 2^246*(mass F+δ) := by unfold s; rw [eq]
  have hlo : (V:ℚ) ≤ s := by linarith only [hs,h.floor.1,hδ]
  have hhi : s < V+(2:ℚ)^30 := by linarith only [hs,h.floor.2,hδ']
  have hu : s < 3*(2:ℚ)^246 := by linarith only [hs,cap60 hp hc,hδ']
  have ht : 0 ≤ t := by
    unfold t
    apply mul_nonneg (by positivity)
    rw [sub_nonneg, div_le_div_iff₀ h2 h0]
    exact mul_self_le_mul_self h0.le h1.le
  have hv : t^2+2^494=s^2 := by
    unfold s t
    field_simp
    ring
  obtain ⟨ha,hb⟩ := root_err (v := (V:ℚ)) (y := (Y:ℚ)) (by exact_mod_cast h.lower)
    (by positivity) ht (by exact_mod_cast h.sq.1) (by exact_mod_cast h.sq.2) hlo hhi hu
    (by exact_mod_cast hr.w : (2:ℚ)^31 ≤ W) (by exact_mod_cast hw) hv
  have he : (m:ℚ)*((s+t)-(V+Y:ℚ)) =
      ((n:ℚ)-m)*2^247 - m*((V:ℚ)+Y-2^247) := by
    unfold s t
    field_simp
    ring
  have h4 := mul_nonneg h0.le ha
  have h5 : (m:ℚ)*((s+t)-(V+Y:ℚ)) < 2^86*W := by
    have hn := mul_le_mul_of_nonneg_right h3.le (show 0 ≤ (W:ℚ) by exact_mod_cast (show (0:ℤ) ≤ W by linarith only [hr.w]))
    linarith only [mul_lt_mul_of_pos_left hb h0,hn]
  rw [he] at h4 h5
  apply separates (u := (n:ℤ)-m) (m := (m:ℤ)) hr
  · exact_mod_cast hm
  · exact_mod_cast hmn.trans hmax
  · exact_mod_cast h4
  · exact_mod_cast h5

#print axioms no_approx

end E307.Level13

