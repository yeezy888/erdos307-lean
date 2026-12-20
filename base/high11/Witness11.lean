import Gap11

/-! A short signed Euclidean row separates a proposed rational from the computed root. -/
namespace E307.Level11
open Finset
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096


/-- A positive remainder with primitive coefficients. -/
structure Row (X c d r : ℤ) : Prop where
  repr : r = c*2^247 + d*X
  bez : ∃ i j : ℤ, c*i+d*j=1
  den : -(2^118) ≤ d ∧ d ≤ 2^118
  size : 2^129 ≤ r ∧ r < 2^170

theorem separates {X c d r m u : ℤ} (h : Row X c d r) (hm : 0 < m)
    (hm' : m < 2^76) (he : 0 ≤ u*2^247-m*X) (he' : u*2^247-m*X < 2^127) : False := by
  let E := u*2^247-m*X
  have e : 0 ≤ E := he
  have e' : E < 2^127 := he'
  have eq : (m*c+d*u)*2^247 = m*r+d*E := by unfold E; rw [h.repr]; ring
  have r0 : 0 < r := by linarith only [h.size.1]
  have mr := mul_pos hm r0
  have mr' : m*r < 2^246 := by
    have hc := mul_lt_mul_of_pos_right hm' r0
    linarith only [hc,h.size.2]
  have lo := mul_le_mul_of_nonneg_right h.den.1 e
  have hi := mul_le_mul_of_nonneg_right h.den.2 e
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
    linarith only [h2,hwE,h.size.1,e']
  · have h1 := mul_pos hr r0
    linarith only [h1,hwE,e]

/-- The integer square root used by the support test is bracketed, not assumed exact. -/
structure Bracket (F : Bag) (V Y : ℕ) : Prop where
  lower : 2^247 + 2^178 ≤ V
  floor : (V:ℚ) ≤ 2^246 * mass F ∧ 2^246 * mass F < V + (60:ℚ)
  sq : Y^2 + 2^494 ≤ V^2 ∧ V^2 < (Y+1)^2 + 2^494

theorem root_err {v y s t : ℚ} (hv : 2^247 + 2^178 ≤ v)
    (hy : 0 ≤ y) (ht : 0 ≤ t)
    (h1 : y^2 + 2^494 ≤ v^2) (h2 : v^2 < (y+1)^2 + 2^494)
    (hs : v ≤ s) (hs' : s < v+2^13) (hu : s < 3*2^246)
    (hts : t^2 + 2^494 = s^2) :
    0 ≤ (s+t)-(v+y) ∧ (s+t)-(v+y) < 2^51 := by
  have hv0 : 0 < v := by linarith only [hv]
  have hsq := mul_self_le_mul_self hv0.le hs
  have hyt : y ≤ t := by
    by_contra! h
    nlinarith only [h1,hts,hsq,mul_pos (sub_pos.mpr h) (show 0 < y+t by linarith)]
  have ht' : t < s := by
    by_contra! h
    have h3 := mul_self_le_mul_self (hv0.le.trans hs) h
    linarith only [hts,h3]
  have hy' : 2^213 ≤ y := by
    have h3 := mul_self_le_mul_self (by norm_num : (0:ℚ) ≤ 2^247+2^178) hv
    by_contra! h
    have h4 := mul_self_le_mul_self hy h.le
    nlinarith only [h2,h3,h4,h]
  have hsmall : s^2-v^2 < 2^262 := by
    have he := mul_lt_mul_of_pos_right (show s-v < 2^13 by linarith) (show 0 < s+v by linarith)
    nlinarith only [he,hs,hu]
  have ht0 : t-y < 2^50 := by
    by_contra! h
    have h4 := mul_le_mul_of_nonneg_right h (show 0 ≤ t+y by linarith)
    nlinarith only [h4,hts,hsmall,h2,hy',hyt,hu,ht']
  constructor <;> linarith only [hs,hs',ht0,hyt]


theorem no_approx {F : Bag} {V Y : ℕ} {c d r : ℤ}
    (h : Bracket F V Y) (hr : Row ((V:ℤ)+Y-2^247) c d r) : ¬Approx60 F := by
  rintro ⟨hp,hc,_,_,m,n,hm,hmn,hmax,δ,hδ,hδ',eq⟩
  let s : ℚ := 2^246 * ((n:ℚ)/m+(m:ℚ)/n)
  let t : ℚ := 2^246 * ((n:ℚ)/m-(m:ℚ)/n)
  have h0 : (0:ℚ) < m := by exact_mod_cast hm
  have h1 : (m:ℚ) < n := by exact_mod_cast hmn
  have h2 := h0.trans h1
  have h3 : (m:ℚ) < 2^76 := by exact_mod_cast hmn.trans hmax
  have hs : s = 2^246*(mass F+δ) := by unfold s; rw [eq]
  have hlo : (V:ℚ) ≤ s := by linarith only [hs,h.floor.1,hδ]
  have hhi : s < V+(2:ℚ)^13 := by linarith only [hs,h.floor.2,hδ']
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
    (by positivity) ht (by exact_mod_cast h.sq.1) (by exact_mod_cast h.sq.2) hlo hhi hu hv
  have he : (m:ℚ)*((s+t)-(V+Y:ℚ)) =
      ((n:ℚ)-m)*2^247 - m*((V:ℚ)+Y-2^247) := by
    unfold s t
    field_simp
    ring
  have h4 := mul_nonneg h0.le ha
  have h5 : (m:ℚ)*((s+t)-(V+Y:ℚ)) < 2^127 := by
    linarith only [mul_lt_mul_of_pos_left hb h0,h3]
  rw [he] at h4 h5
  apply separates (u := (n:ℤ)-m) (m := (m:ℤ)) hr
  · exact_mod_cast hm
  · exact_mod_cast hmn.trans hmax
  · exact_mod_cast h4
  · exact_mod_cast h5

#print axioms no_approx

end E307.Level11

