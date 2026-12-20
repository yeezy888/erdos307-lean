import Tables

namespace E307
open Finset

private theorem first50 {A : Bag} (ha : Primes A) (h : 2 ≤ mass A) : 51 ≤ A.card := by
  have hu := cut (lo := 2) (hi := 230) (by decide) (by decide) ha (fun p hp => (ha p hp).two_le)
  rw [pool50.1] at hu
  by_contra! hs
  have hh : (A.card : ℚ) ≤ 50 := by exact_mod_cast (show A.card ≤ 50 by omega)
  push_cast at hu
  linarith only [hu, h, hh, pool50.2]

theorem first213 {A : Bag} (ha : Primes A) (h : A.card ≤ 213) : mass A < 224/100 := by
  have hu := cut (lo := 2) (hi := 1307) (by decide) (by decide) ha (fun p hp => (ha p hp).two_le)
  rw [pool213.1] at hu
  have hh : (A.card : ℚ) ≤ 213 := by exact_mod_cast h
  push_cast at hu
  linarith only [hu, hh, pool213.2]

theorem reciprocal_gap {x y u r : ℚ} (h : x*y = 1) (hx : 0 ≤ x)
    (hs : x+y ≤ r) (hu : 2*u ≤ r) (ht : u*(r-u) < 1) : u < x := by
  by_contra! w
  have hw : 0 ≤ (u-x)*(r-u-x) := mul_nonneg (by linarith) (by linarith)
  have hv := mul_le_mul_of_nonneg_left hs hx
  linarith only [hw, hv, h, ht]

theorem order_three {P : Bag} (ht : P.card = 3) :
    ∃ a b g : ℕ, a < b ∧ b < g ∧ P = {a,b,g} := by
  obtain ⟨g,hg,hm⟩ := exists_max_image P (fun x => x) (card_pos.mp (by omega))
  have hc := card_erase_add_one hg
  obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp (show (P.erase g).card = 2 by omega)
  have hg' : ∀ t ∈ ({x,y} : Bag), t < g := by
    intro t ht'
    rw [← he] at ht'
    obtain ⟨hne,hmem⟩ := mem_erase.mp ht'
    exact lt_of_le_of_ne (hm _ hmem) hne
  have hs : P = insert g ({x,y} : Bag) := by rw [← he, insert_erase hg]
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨x,y,g,h,hg' y (by simp),by rw [hs]; ext; simp; tauto⟩
  · exact ⟨y,x,g,h,hg' x (by simp),by rw [hs]; ext; simp; tauto⟩

theorem triple_num {a b g : ℕ} (hab : a < b) (hbg : b < g) :
    N {a,b,g} = (a+b)*g + a*b := by
  have h1 := hab.ne
  have h2 := hbg.ne
  have h3 := (hab.trans hbg).ne
  simp [N, D, h1, h2, h3, Finset.erase_insert_of_ne]
  ring

theorem triple_mass {a b g : ℕ} (hab : a < b) (hbg : b < g) :
    mass {a,b,g} = 1 / (a : ℚ) + 1 / (b : ℚ) + 1 / (g : ℚ) := by
  simp [mass, hab.ne, hbg.ne, (hab.trans hbg).ne, add_assoc]

private theorem gap_missing {P Q : Bag} (hp : Primes P) (hq : Primes Q)
    (e : mass P * mass Q = 1) (hc : (P ∪ Q).card ≤ 212)
    {r : ℕ} (hr : Nat.Prime r) (hl : r ≤ 7) (hrp : r ∉ P) (hrq : ¬ r ∣ D Q) :
    701/1000 < mass P := by
  have hn : r ∉ P ∪ Q := by
    simp only [mem_union, not_or]
    exact ⟨hrp, fun h => hrq (dvdD h)⟩
  have ha : Primes (insert r (P ∪ Q)) := by
    intro p h
    simp only [mem_insert, mem_union] at h
    rcases h with rfl | h | h
    · exact hr
    · exact hp p h
    · exact hq p h
  have hu := first213 ha (by rw [card_insert_of_notMem hn]; omega)
  unfold mass at hu
  rw [sum_insert hn, sum_union (separated hp hq e)] at hu
  have hl' : 1/(7 : ℚ) ≤ 1/(r : ℚ) := one_div_le_one_div_of_le
    (by exact_mod_cast hr.pos) (by exact_mod_cast hl)
  apply reciprocal_gap (r := 224/100 - 1/7) e (mass_nonneg P) _ (by norm_num) (by norm_num)
  unfold mass
  linarith only [hl', hu]

/-- Reduction to the only triple that can attain a total at most 212. -/
theorem shape {P Q : Bag} (hp : Primes P) (hq : Primes Q) (ht : P.card = 3)
    (e : mass P * mass Q = 1) (hc : (P ∪ Q).card ≤ 212) :
    ∃ g : ℕ, 1000000 ≤ g ∧ P = {2,3,g} ∧ D Q = 5*g + 6 ∧ N Q = 6*g := by
  have hd := separated hp hq e
  have hu : Primes (P ∪ Q) := by
    intro p h
    exact (mem_union.mp h).elim (hp p) (hq p)
  have hs : mass (P ∪ Q) = mass P + mass Q := sum_union hd
  have he : 2 ≤ mass (P ∪ Q) := by
    rw [hs]
    by_contra! hh
    have h1 := mass_nonneg P
    have h2 := mass_nonneg Q
    have ht' : 0 < (2 - (mass P + mass Q)) * (2 + (mass P + mass Q)) :=
      mul_pos (by linarith) (by linarith)
    linarith only [sq_nonneg (mass P - mass Q), ht', e]
  have hm := first50 hu he
  rw [card_union_of_disjoint hd] at hm
  have hpow : 2^48 ≤ D Q :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 48 ≤ Q.card by omega)).trans
      (Q.pow_card_le_prod (fun p => p) 2 (fun p h => (hq p h).two_le))
  have hupper := first213 hu (by omega)
  rw [hs] at hupper
  have hmass := reciprocal_gap (u := 3/5) e (mass_nonneg P) hupper.le
    (by norm_num) (by norm_num)
  obtain ⟨a,b,g,hab,hbg,rfl⟩ := order_three ht
  have hA := hp a (by simp)
  have hB := hp b (by simp)
  have hnq := exchange hp hq e
  rw [triple_num hab hbg] at hnq
  have hg : 1000000 ≤ g := by
    by_contra! hg'
    rw [hnq] at hpow
    have ht1 := Nat.mul_le_mul (show a+b ≤ 2000000 by omega) (show g ≤ 1000000 by omega)
    have ht2 := Nat.mul_le_mul (show a ≤ 1000000 by omega) (show b ≤ 1000000 by omega)
    omega
  have hg' : 1 / (g : ℚ) ≤ 1/1000000 := one_div_le_one_div_of_le
    (by norm_num) (by exact_mod_cast hg)
  have ht' := triple_mass hab hbg
  rw [ht'] at hmass
  have ha : a = 2 := by
    by_contra hh
    have h1 : 1 / (a : ℚ) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (show 3 ≤ a from by have := hA.two_le; omega))
    have h2 : 1 / (b : ℚ) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (show 4 ≤ b from by have := hA.two_le; omega))
    linarith only [hg', h1, h2, hmass]
  subst a
  have hb : b < 11 := by
    by_contra! hh
    have h1 : 1 / (b : ℚ) ≤ 1/11 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast hh)
    push_cast at hmass
    linarith only [hg', h1, hmass]
  have hb' : b = 3 ∨ b = 5 ∨ b = 7 := by
    have h9 : b ≠ 9 := fun h => (by decide : ¬Nat.Prime 9) (h ▸ hB)
    have ho := hB.eq_two_or_odd
    omega
  have h3 : b = 3 := by
    rcases hb' with h | rfl | rfl
    · exact h
    · have hn : ¬ 7 ∣ D Q := by rw [hnq]; omega
      have h := gap_missing hp hq e hc (by decide : Nat.Prime 7) (by decide)
        (by simp; omega) hn
      rw [ht'] at h
      push_cast at h
      linarith only [h, hg']
    · have hn : ¬ 3 ∣ D Q := by rw [hnq]; omega
      have h := gap_missing hp hq e hc (by decide : Nat.Prime 3) (by decide)
        (by simp; omega) hn
      rw [ht'] at h
      push_cast at h
      linarith only [h, hg']
  subst b
  refine ⟨g,hg,rfl,by omega,?_⟩
  rw [← exchange hq hp (by rw [mul_comm, e])]
  simp [D, show 2 ≠ g by omega, show 3 ≠ g by omega]
  ring

end E307
