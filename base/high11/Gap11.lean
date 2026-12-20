import Ten11

/-! The height-free gap after erasing one prime. -/
namespace E307.Level11
open Finset
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

structure Low (P Q : Bag) (z : ℕ) : Prop extends WithMax P Q z where
  cut : ∀ p ∈ P.erase z, p < 797

variable {P Q : Bag} {z : ℕ}

def err (G Q : Bag) : ℚ := ((D G:ℚ) / mass G) / D Q

theorem Low.dg (h : Low P Q z) : D (P.erase z) < 2^75 :=
  prod10 (h.hp.sub (erase_subset _ _)) h.toWithMax.ten h.toWithMax.left h.cut
    h.toWithMax.massBounds.1

theorem Low.gap (h : Low P Q z) :
    let G := P.erase z
    0 < mass G ∧ 0 < err G Q ∧ err G Q < 1/2^234 ∧
    mass Q + err G Q = 1 / mass G := by
  let G := P.erase z
  have hg : Primes G := h.hp.sub (erase_subset _ _)
  have hl : 92/100 < mass G := h.toWithMax.massBounds.1
  have h0 : 0 < mass G := by linarith
  have hd := posD' hg
  have hq := posD' h.hq
  have hq' : (2:ℚ)^310 < D Q := by exact_mod_cast h.toStart.huge
  have ha : (D G : ℚ) < 2^75 := by exact_mod_cast h.dg
  have hr : (D G:ℚ) / mass G < 2^76 := (div_lt_iff₀ h0).mpr (by linarith only [ha,hl])
  have hb : (D G:ℚ) / mass G / D Q < 1 / 2^234 := by
    rw [div_lt_iff₀ hq]
    linarith only [hr,hq']
  refine ⟨h0,div_pos (div_pos hd h0) hq,hb,?_⟩
  have hn : (D Q:ℚ)*mass Q = D G * (z:ℚ) := by
    rw [ratio h.hq,← exchange h.hq h.hp ((mul_comm _ _).trans h.eq),← splitD h.hz]
    push_cast
    rfl
  have hx : (D Q:ℚ) = D G * mass G * z + D G := by
    rw [exchange h.hp h.hq h.eq,addN h.hp h.hz,ratio hg]
    push_cast
    rfl
  change mass Q + (D G : ℚ) / mass G / D Q = 1 / mass G
  field_simp
  nlinarith only [congrArg (fun t : ℚ => mass G*t) hn,hx]

def Approx60 (F : Bag) : Prop :=
  Primes F ∧ F.card = 60 ∧ (∀ p ∈ F, p ≤ 300000) ∧ 2 < mass F ∧
    ∃ m n : ℕ, 0 < m ∧ m < n ∧ n < 2^76 ∧
      ∃ δ : ℚ, 0 < δ ∧ δ < 1 / 2^234 ∧
        mass F + δ = (n:ℚ)/m + (m:ℚ)/n

theorem Low.approx (h : Low P Q z) (hq : ∀ p ∈ Q, p ≤ 300000) :
    Approx60 (P.erase z ∪ Q) := by
  let G := P.erase z
  have hg : Primes G := h.hp.sub (erase_subset _ _)
  have hd := Disjoint.mono_left (erase_subset z P) h.toStart.disj
  have hc : (G ∪ Q).card = 60 := by rw [card_union_of_disjoint hd,h.toWithMax.ten,h.cq]
  have hf : ∀ p ∈ G ∪ Q, p ≤ 300000 := by
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact le_trans (h.cut p hp).le (by decide)
    · exact hq p hp
  obtain ⟨h0,he,he',hf'⟩ := h.gap
  have hd0 : 0 < D G := posD hg
  have hu : mass G < 1081/1000 := h.toWithMax.massBounds.2
  have hm : D G < 2^75 := h.dg
  have hn : 0 < N G := by
    have v := mul_pos (posD' hg) h0
    rw [ratio hg] at v
    exact_mod_cast v
  have hn' : N G < 2^76 := by
    have hd' : (D G:ℚ) < 2^75 := by exact_mod_cast hm
    have hh : (N G:ℚ) < 2^76 := by
      rw [← ratio hg]
      linarith only [hd',mul_lt_mul_of_pos_left hu (posD' hg)]
    exact_mod_cast hh
  have hn0 : D G ≠ N G := by
    intro ht
    have h1 : D G = 1 := by
      have hs := reduced hg
      rw [← ht] at hs
      simpa [Nat.Coprime] using hs
    have h2 : 2 ∣ D G := dvdD h.toWithMax.left
    omega
  have hmass : mass G = (N G:ℚ) / D G := by
    rw [eq_div_iff (posD' hg).ne',mul_comm,ratio hg]
  have htotal : mass (G ∪ Q) + err G Q = (N G:ℚ)/D G + (D G:ℚ)/N G := by
    rw [show mass (G ∪ Q) = mass G + mass Q from sum_union hd,add_assoc,hf',
      hmass,one_div,inv_div]
  have hi : ∃ m n : ℕ, 0 < m ∧ m < n ∧ n < 2^76 ∧
      mass (G ∪ Q) + err G Q = (n:ℚ)/m+(m:ℚ)/n := by
    rcases lt_or_gt_of_ne hn0 with h1|h1
    · exact ⟨_,_,hd0,h1,hn',htotal⟩
    · exact ⟨_,_,hn,h1,by omega,htotal.trans (add_comm _ _)⟩
  obtain ⟨m,n,hm0,hmn,hmax,ht⟩ := hi
  refine ⟨primeUnion hg h.hq,hc,hf,?_,m,n,hm0,hmn,hmax,_,he,he',ht⟩
  have h1 : (m:ℚ)+1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hmn)
  have h2 : (m:ℚ)*n < 2^152 := by
    exact_mod_cast (show m*n < 2^152 by
      have h2 := Nat.mul_lt_mul_of_lt_of_lt (hmn.trans hmax) hmax
      norm_num at h2 ⊢
      exact h2)
  have h3 : 0 < (m:ℚ) := by exact_mod_cast hm0
  have h4 : 0 < (n:ℚ) := by linarith only [h1,h3]
  have hh : (2:ℚ)+1/2^152 ≤ (n:ℚ)/m+(m:ℚ)/n := by
    field_simp
    nlinarith only [sq_nonneg ((n:ℚ)-m-1),h1,h2]
  change 2 < mass (G ∪ Q)
  change err G Q < _ at he'
  linarith only [hh,ht,he']

end E307.Level11

