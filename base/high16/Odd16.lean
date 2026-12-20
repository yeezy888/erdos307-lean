import Block

/-! The odd fifteen-prime block used for the 16 by 45 split. -/
namespace E307.Level16
open Finset E307.Level13
set_option maxHeartbeats 4500000
set_option exponentiation.threshold 4096

theorem big45 {Q : Bag} (hq : Primes Q) (hc : Q.card = 45) (hl : ∀ p ∈ Q, 2 ≤ p) :
    2^264 < D Q := by
  let R := pool 2 199
  obtain ⟨hr, hd, _⟩ := pool_sound (lo := 2) (hi := 199) (k := 45)
    (d := 39195588149163123383161804554421175259738677336198748467804183290796540382737190)
    (n := 76196574135067008118914163673288637004399442476398684669741544152346284384175423)
    (by decide) (by decide +kernel)
  have hv : (R \ Q).card = (Q \ R).card := by
    have h := card_sdiff_add_card_inter R Q
    have h' := card_sdiff_add_card_inter Q R
    change R.card = _ at hr
    rw [inter_comm,hr] at h
    omega
  have h1 : D (R \ Q) ≤ 199^(R \ Q).card := by
    apply prod_le_pow_card
    exact fun _ hp => (fits (lo := 2) (hi := 199) (mem_sdiff.mp hp).1).2.le
  have h2 : 199^(Q \ R).card ≤ D (Q \ R) := by
    apply pow_card_le_prod
    intro p hp
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hp
    exact le_of_not_gt (fun h => hn (covers (hq p hm) (hl p hm) h))
  have h3 : 2^264 < D R := by rw [show D R = _ from hd]; norm_num
  refine h3.trans_le ?_
  rw [← partsD R Q, ← partsD Q R, inter_comm]
  rw [hv] at h1
  exact Nat.mul_le_mul_right _ (h1.trans h2)

theorem big60 {Q : Bag} (hq : Primes Q) (hc : Q.card = 60) (hl : ∀ p ∈ Q, 2 ≤ p) :
    2^383 < D Q := by
  let R := pool 2 283
  obtain ⟨hr, hd, _⟩ := pool_sound (lo := 2) (hi := 283) (k := 60)
    (d := 24647906487115793512432470614609487044327490547070674282967249490409801198254927547005559122946385681862066942895590)
    (n := 49441454257114018087468904381200200306187114716596773051146578349540075761623088834753270866109105006229897931204393)
    (by decide) (by decide +kernel)
  have hv : (R \ Q).card = (Q \ R).card := by
    have h := card_sdiff_add_card_inter R Q
    have h' := card_sdiff_add_card_inter Q R
    change R.card = _ at hr
    rw [inter_comm,hr] at h
    omega
  have h1 : D (R \ Q) ≤ 283^(R \ Q).card := by
    apply prod_le_pow_card
    exact fun _ hp => (fits (lo := 2) (hi := 283) (mem_sdiff.mp hp).1).2.le
  have h2 : 283^(Q \ R).card ≤ D (Q \ R) := by
    apply pow_card_le_prod
    intro p hp
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hp
    exact le_of_not_gt (fun h => hn (covers (hq p hm) (hl p hm) h))
  have h3 : 2^383 < D R := by rw [show D R = _ from hd]; norm_num
  refine h3.trans_le ?_
  rw [← partsD R Q, ← partsD Q R, inter_comm]
  rw [hv] at h1
  exact Nat.mul_le_mul_right _ (h1.trans h2)

def cost (p : ℕ) : ℕ := 1000000 / p + 1
def smalls := candidates 3 160

def ok : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, d => decide (d ≤ 10000000)
  | k+1, low, u, d =>
    decide (u+(k+10)*cost 160 ≤ 925000) &&
    smalls.all fun p => decide (p < low) ||
        decide (u+(k+10)*cost p ≤ 925000) || ok k (p+1) (u+cost p) (d*p)

set_option maxRecDepth 8192
theorem small_table : ok 6 3 0 1 = true := by decide +kernel

theorem cost_up {p : ℕ} (hp : 0 < p) : 1000000 * (1/(p:ℚ)) ≤ cost p := by
  have h : 1000000 ≤ cost p * p := by
    unfold cost
    have hi := Nat.mod_add_div 1000000 p
    have hl := Nat.mod_lt 1000000 hp
    rw [Nat.add_mul,one_mul,mul_comm]
    omega
  rw [←mul_div_assoc, mul_one,div_le_iff₀ (by exact_mod_cast hp)]
  exact_mod_cast h

theorem may {S : Bag} {k u b : ℕ} (hk : S.card = k+10) (hb : 0 < b)
    (h : ∀ p ∈ S, b ≤ p) (hu : 925000 < u + (1000000:ℚ) * mass S) :
    925000 < u + (k+10)*cost b := by
  have hr := mul_le_mul_of_nonneg_left (cost_up hb) (Nat.cast_nonneg (α:=ℚ) S.card)
  have h1 : 925000 < (u:ℚ) + S.card*(cost b:ℚ) := by linarith only [hu,hr,tail hb h]
  rw [hk] at h1
  exact_mod_cast h1

theorem descend {k low u d : ℕ} {S : Bag} (hs : Primes S)
    (hk : S.card = k+9) (hl : ∀ p ∈ S, low ≤ p) (h3 : 3 ≤ low)
    (hu : 925000 < u + (1000000:ℚ) * mass S) (ht : ok k low u d = true) :
    ∃ T ⊆ S, T.card = 9 ∧ D S * d ≤ D T * 10000000 := by
  induction k generalizing S u d low with
  | zero =>
    exact ⟨S,Subset.rfl,hk,Nat.mul_le_mul_left _ (of_decide_eq_true ht)⟩
  | succ k ih =>
    rw [ok,Bool.and_eq_true] at ht
    have hn := of_decide_eq_true ht.1
    obtain ⟨p,hp,he,hm⟩ := dropOne hs (show S.card = k+9+1 by omega)
    have p3 := le_trans h3 (hl p hp)
    have pp : p < 160 := by
      by_contra! h
      exact hn.not_gt (may (k:=k) (by omega) (by decide) (fun q hq => le_trans h (hm q hq)) hu)
    have hpm : p ∈ smalls := List.mem_toFinset.mp (covers (hs p hp) p3 pp)
    have c := List.all_eq_true.mp ht.2 p hpm
    have hm' := may (k:=k) (by omega) (hs p hp).pos hm hu
    simp only [Bool.or_eq_true,decide_eq_true_eq] at c
    have hk' : ok k (p+1) (u+cost p) (d*p) = true := by
      rcases c with (h|h)|h
      · exact ((hl p hp).not_gt h).elim
      · exact (hm'.not_ge h).elim
      · exact h
    have hl' : ∀ q ∈ S.erase p, p+1 ≤ q := by
      intro q hq
      exact Nat.succ_le_of_lt (lt_of_le_of_ne (hm q (mem_erase.mp hq).2) (mem_erase.mp hq).1.symm)
    have hu' : 925000 < ((u+cost p:ℕ):ℚ) + 1000000*mass (S.erase p) := by
      push_cast
      linarith only [hu,splitMass hp,cost_up (hs p hp).pos]
    obtain ⟨T,hT,ct,hD⟩ := ih (hs.sub (erase_subset _ _)) he hl' (by omega) hu' hk'
    refine ⟨T,hT.trans (erase_subset _ _),ct,?_⟩
    rw [← splitD hp]
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hD

theorem odd_block {G : Bag} (hg : Primes G) (hc : G.card = 15)
    (h2 : 2 ∉ G) (hl : 925/1000 < mass G) :
    ∃ T ⊆ G, T.card = 9 ∧ D (G \ T) ≤ 10000000 := by
  have h3 : ∀ p ∈ G, 3 ≤ p := by
    intro p hp
    have a := (hg p hp).two_le
    have b : p ≠ 2 := by rintro rfl; contradiction
    omega
  obtain ⟨T,hs,ht,h⟩ := descend hg hc h3 (by decide) (by norm_num; linarith) small_table
  have h1 : D (G \ T) * D T = D G := prod_sdiff hs
  refine ⟨T,hs,ht,?_⟩
  apply le_of_mul_le_mul_right _ (posD (hg.sub hs))
  rw [h1,mul_comm 10000000]
  simpa using h

end E307.Level16

