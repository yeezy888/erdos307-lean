import AffineGap
open Finset
namespace E307.PS.Gate

variable {x y : Bag × Bag} {A B C P Q S : Bag} {p q d H T J : ℕ} {F : Finset (Bag × Bag)}
variable {k : Frame}

variable {r s W : ℕ}

noncomputable def affBox (k : Frame) (r s W : ℕ) :=
  allInc (pool (r^2)) (pool (s^2)) (Ico W (2*W)) (center k)

def Encoded (k : Frame) (x : Bag × Bag) (r s W : ℕ) :=
  ∃ z ∈ affBox k r s W, D x.1 = D z.2.1 * D z.2.2

theorem encode (hx : Good k J x) (ha : A ⊆ x.1) (hb : B ⊆ x.2)
    (hu : D A ≤ r^2) (hv : D (x.1 \ A) ≤ s^2) (hd : W ≤ D B) (he : D B < 2*W) :
    Encoded k x r s W := by
  have hc := cop_d hx hb
  have hm := hc
  rw [split_prod ha] at hm
  obtain ⟨h₁,h₂⟩ := Nat.coprime_mul_iff_left.mp hm
  refine ⟨⟨D B,A,x.1 \ A⟩, mem_sigma.mpr ⟨mem_Ico.mpr ⟨hd,he⟩,?_⟩,split_prod ha⟩
  apply mem_filter.mpr
  refine ⟨mem_product.mpr ⟨mem_filter.mpr ⟨pool_mem (hx.1.sub ha) hu,h₁⟩,
    mem_filter.mpr ⟨pool_mem (hx.1.sub sdiff_subset) hv,h₂⟩⟩,?_⟩
  change residue (D B) A = center k (D B) - residue (D B) (x.1 \ A)
  rw [eq_sub_iff_add_eq,← res_split hx.1 ha hc]
  exact local_eq hx hb

theorem encoded_le (h : ∀ x ∈ F, Good k J x ∧ Encoded k x r s W) :
    F.card ≤ (affBox k r s W).card := by
  let g := fun x : Bag × Bag => D x.1
  let f : Event → ℕ := fun z => D z.2.1 * D z.2.2
  have hi : Set.InjOn g F := fun x hx y hy e => point_inj (h x hx).1 (h y hy).1 e
  rw [← card_image_of_injOn hi]
  apply le_trans _ (card_image_le (s:=affBox k r s W) (f:=f))
  apply card_le_card
  intro n hn
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
  obtain ⟨z,hz,he⟩ := (h _ hx).2
  exact mem_image.mpr ⟨z,hz,he.symm⟩

set_option maxHeartbeats 800000

theorem aff_pre (k : Frame) (h : Scales T J r s W) :
    (affBox k r s W).card^2 * W^4 ≤
      (r*s)^2 * ((W^3+3208*J^5*r^5)*(W^3+3208*J^5*s^5)) := by
  obtain ⟨hr,hs,h₁,h₂,hw,_⟩ := h
  have hc := joint_bound (ds := Ico W (2*W)) (pool (r^2)) (pool (s^2))
    (fun d hd => hw.trans_le (mem_Ico.mp hd).1) (center k)
  let f (u : ℕ) := ∑ d ∈ Ico W (2*W), (events (pool (u^2)) d).card
  calc
    _ ≤ (f r * f s)*W^4 := Nat.mul_le_mul_right _ hc
    _ = (f r*W^2)*(f s*W^2) := by ring
    _ ≤ _ := (Nat.mul_le_mul (side_bound hr h₁ hw) (side_bound hs h₂ hw)).trans
        (le_of_eq (by ring))

theorem aff_bound (k : Frame) (ht : 0 < T) (hj : 0 < J) (h : Scales T J r s W) :
    (affBox k r s W).card ≤ 2^29 * J^5 * T^47 := by
  have base := aff_pre k h
  obtain ⟨_,_,_,_,hw,hr,hs,hrs,h₁,h₂⟩ := h
  have hh := diag_exp hj hrs h₂
  have hrr := mixed_exp ht hrs hr h₁
  have hss := mixed_exp ht (show s*r ≤ 16*T^24 by rwa [mul_comm]) hs h₁
  have htt := off_exp (J:=J) ht hrs h₁
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < W^4)
  apply base.trans
  apply le_trans _ (le_of_eq (show 2^56 * J^10 * T^94 * W^4 + 2^56 * J^10 * T^94 * W^4 +
      (2^56 * J^10 * T^94 * W^4 + 2^56 * J^10 * T^94 * W^4) =
      (2^29*J^5*T^47)^2 * W^4 by ring))
  exact le_trans (le_of_eq (by ring)) (Nat.add_le_add (Nat.add_le_add hh hrr) (Nat.add_le_add hss htt))

#print axioms aff_bound
end E307.PS.Gate

