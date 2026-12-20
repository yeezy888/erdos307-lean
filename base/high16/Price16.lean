import Split16

/-! Product bound using two rational weights and the reciprocal identity. -/
namespace E307.Level16
open Finset
set_option maxHeartbeats 900000
set_option exponentiation.threshold 15000
set_option maxRecDepth 8000

def bits (p : ℕ) := (p^100).log2+1
def premium (p : ℕ) : ℕ :=
  if 3 ≤ p ∧ p < 797 then 10000 * bits p + 75 * cost p - 8220000 else 0
def price (p : ℕ) := premium p + 580 * cost p

theorem table : (pool 2 283).card = 60 ∧
    (∑ p ∈ pool 2 283, price p) = 1200736475 := by decide +kernel

theorem inside : (candidates 2 283).all (fun p => decide (2250000 ≤ price p)) = true :=
  by decide +kernel

theorem outside : (candidates 283 797).all (fun p => decide (price p ≤ 2250000)) = true :=
  by decide +kernel

theorem outer {p : ℕ} (hp : Nat.Prime p) (hn : p ∉ pool 2 283) :
    price p ≤ 2250000 := by
  have hl : 283 ≤ p := le_of_not_gt (fun hu => hn (covers hp hp.two_le hu))
  by_cases h : p < 797
  · exact of_decide_eq_true (List.all_eq_true.mp outside p
      (List.mem_toFinset.mp (covers hp hl h)))
  have hx : 1000000 / p ≤ 1000000 / 797 := Nat.div_le_div_left (by omega) (by decide)
  unfold price premium cost
  rw [if_neg (by omega)]
  omega

variable {P Q F G : Bag} {z : ℕ}

theorem maximize {T F : Bag} {w : ℕ → ℕ} {M : ℕ}
    (he : T.card = F.card) (hin : ∀ p ∈ T, M ≤ w p)
    (hout : ∀ p ∈ F, p ∉ T → w p ≤ M) :
    (∑ p ∈ F, w p) ≤ (∑ p ∈ T, w p) := by
  have hcard : (T \ F).card = (F \ T).card := by
    have h := card_sdiff_add_card_inter T F
    have h' := card_sdiff_add_card_inter F T
    rw [inter_comm] at h
    omega
  have hu : (∑ p ∈ F \ T, w p) ≤ ∑ _p ∈ F \ T, M := by
    exact sum_le_sum fun _ hp => hout _ (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2
  have hl : (∑ _p ∈ T \ F, M) ≤ ∑ p ∈ T \ F, w p :=
    sum_le_sum fun _ hp => hin _ (mem_sdiff.mp hp).1
  have split (A B : Bag) : (∑ p ∈ A \ B, w p) + (∑ p ∈ A ∩ B, w p) =
      ∑ p ∈ A, w p := by
    have ha : A \ (A ∩ B) = A \ B := by
      ext p
      simp only [mem_sdiff, mem_inter]
      tauto
    rw [← ha,sum_sdiff (inter_subset_left : A ∩ B ⊆ A)]
  rw [sum_const] at hu hl
  rw [hcard] at hl
  rw [← split F T,← split T F,inter_comm]
  exact Nat.add_le_add_right (hu.trans hl) _

theorem total (hf : Primes F) (hc : F.card = 60) :
    ∑ p ∈ F, price p ≤ 1200736475 := by
  have hin : ∀ p ∈ pool 2 283, 2250000 ≤ price p := by
    intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp inside p (List.mem_toFinset.mp hp))
  exact (maximize (w:=price) (table.1.trans hc.symm) hin (fun p hp => outer (hf p hp))).trans_eq table.2

theorem cost_bound (hx : Primes G) :
    1000000 * mass G ≤ ((∑ p ∈ G, cost p:ℕ):ℚ) := by
  unfold mass
  rw [mul_sum,Nat.cast_sum]
  exact sum_le_sum fun p hp => cost_up (hx p hp).pos

theorem linear {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (he : x*y=1) :
    12327/10 < 655*x+580*y := by
  by_contra! h
  have hz : 0 ≤ 655*x+580*y := by linarith
  nlinarith only [mul_self_le_mul_self hz h, sq_nonneg (655*x-580*y),he]

theorem bound_bits (h : WithMax P Q z) (cut : ∀ p ∈ P.erase z, p < 797) :
    ∑ p ∈ P.erase z, bits p < 9134 := by
  let G := P.erase z
  let F := G ∪ Q
  have hg : Primes G := h.hp.sub (erase_subset _ _)
  have hd : Disjoint G Q := Disjoint.mono_left (erase_subset _ _) h.toStart.disj
  have hf : Primes F := Level13.primeUnion hg h.hq
  have hc : F.card = 60 := by unfold F G; rw [card_union_of_disjoint hd,h.block,h.cq]
  have ht := total hf hc
  have hs : (∑ p ∈ G, premium p) ≤ ∑ p ∈ F, premium p :=
    sum_le_sum_of_subset subset_union_left
  have hu : (∑ p ∈ G, (10000 * bits p + 75 * cost p)) ≤
        ∑ p ∈ G, (premium p + 8220000) := by
    apply sum_le_sum
    intro p hp
    have hl := (hg p hp).two_le
    have he : p ≠ 2 := by rintro rfl; exact h.left hp
    rw [premium, if_pos (And.intro (show 3 ≤ p by omega) (cut p hp))]
    omega
  simp only [sum_add_distrib,← mul_sum,sum_const] at hu
  simp only [price,sum_add_distrib,← mul_sum] at ht
  have hN : 10000 * (∑ p ∈ G, bits p) +
      75 * (∑ p ∈ G, cost p) + 580 * (∑ p ∈ F, cost p) ≤ 1324036475 := by
    have hx : G.card = 15 := h.block
    rw [hx] at hu
    norm_num at hu
    omega
  have hr : 10000 * ((∑ p ∈ G, bits p:ℕ):ℚ) + 75 * ((∑ p ∈ G, cost p:ℕ):ℚ) +
      580 * ((∑ p ∈ F, cost p:ℕ):ℚ) ≤ 1324036475 := by exact_mod_cast hN
  have hx := linear (mass_nonneg P) (mass_nonneg Q) h.eq
  have he : mass F = mass G + mass Q := sum_union hd
  have hy : mass G + 1/(z:ℚ) = mass P := splitMass h.hz
  have h' : ((∑ p ∈ G, bits p:ℕ):ℚ) < 9134 := by
    linarith only [cost_bound hf,cost_bound hg,hr,hx,he,hy,h.small]
  exact_mod_cast h'


theorem product (h : WithMax P Q z) (cut : ∀ p ∈ P.erase z, p < 797) :
    3 * D (P.erase z) < 2 * 2^92 := by
  have hl : (D (P.erase z))^100 ≤ 2^(∑ p ∈ P.erase z, bits p) := by
    rw [D,← prod_pow,← prod_pow_eq_pow_sum]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun _ _ => Nat.lt_log2_self.le
  have hu := hl.trans (Nat.pow_le_pow_right (by decide) (show (∑ p ∈ P.erase z, bits p) ≤ 9133
    from Nat.le_of_lt_succ (bound_bits h cut)))
  apply (Nat.pow_lt_pow_iff_left (show 100 ≠ 0 by decide)).mp
  rw [mul_pow]
  exact (Nat.mul_le_mul_left (3^100) hu).trans_lt (by decide +kernel)

#print axioms product
end E307.Level16
