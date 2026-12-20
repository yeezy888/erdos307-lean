import Block

/-! The odd thirteen-prime block used for the 14 by 47 split. -/
namespace E307.Level14
open Finset E307.Level13
set_option maxHeartbeats 4500000
set_option exponentiation.threshold 4096

theorem big47 {Q : Bag} (hq : Primes Q) (hc : Q.card = 47) (hl : ∀ p ∈ Q, 2 ≤ p) :
    2^279 < D Q := by
  let R := pool 2 223
  obtain ⟨hr, hd, _⟩ := pool_sound (lo := 2) (hi := 223) (k := 47)
    (d := 1645783550795210387735581011435590727981167322669649249414629852197255934130751870910)
    (n := 3215488142498485484492183158345029261034221047849345857469577412562094716564064084247)
    (by decide) (by decide +kernel)
  have hv : (R \ Q).card = (Q \ R).card := by
    have h := card_sdiff_add_card_inter R Q
    have h' := card_sdiff_add_card_inter Q R
    change R.card = _ at hr
    rw [inter_comm,hr] at h
    omega
  have h1 : D (R \ Q) ≤ 223^(R \ Q).card := by
    apply prod_le_pow_card
    exact fun _ hp => (fits (lo := 2) (hi := 223) (mem_sdiff.mp hp).1).2.le
  have h2 : 223^(Q \ R).card ≤ D (Q \ R) := by
    apply pow_card_le_prod
    intro p hp
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hp
    exact le_of_not_gt (fun h => hn (covers (hq p hm) (hl p hm) h))
  have h3 : 2^279 < D R := by rw [show D R = _ from hd]; norm_num
  refine h3.trans_le ?_
  rw [← partsD R Q, ← partsD Q R, inter_comm]
  rw [hv] at h1
  exact Nat.mul_le_mul_right _ (h1.trans h2)

theorem big53 {Q : Bag} (hq : Primes Q) (hc : Q.card = 53) (hl : ∀ p ∈ Q, 2 ≤ p) :
    17000000 * 2^302 < D Q := by
  let R := pool 2 251
  obtain ⟨hr, hd, _⟩ := pool_sound (lo := 2) (hi := 251) (k := 53)
    (d := 256041159035492609053110100510385311995538591998443060216114576417920917800321526504084465112487730)
    (n := 506873196134241441348690763593294873492730445394823722837469097176314709804649267964680634478659521)
    (by decide) (by decide +kernel)
  have hv : (R \ Q).card = (Q \ R).card := by
    have h := card_sdiff_add_card_inter R Q
    have h' := card_sdiff_add_card_inter Q R
    change R.card = _ at hr
    rw [inter_comm,hr] at h
    omega
  have h1 : D (R \ Q) ≤ 251^(R \ Q).card := by
    apply prod_le_pow_card
    exact fun _ hp => (fits (lo := 2) (hi := 251) (mem_sdiff.mp hp).1).2.le
  have h2 : 251^(Q \ R).card ≤ D (Q \ R) := by
    apply pow_card_le_prod
    intro p hp
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hp
    exact le_of_not_gt (fun h => hn (covers (hq p hm) (hl p hm) h))
  have h3 : 17000000 * 2^302 < D R := by rw [show D R = _ from hd]; norm_num
  refine h3.trans_le ?_
  rw [← partsD R Q, ← partsD Q R, inter_comm]
  rw [hv] at h1
  exact Nat.mul_le_mul_right _ (h1.trans h2)


def cost (p : ℕ) : ℕ := 1000000 / p + 1
def smalls := candidates 3 120

def ok : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, d => decide (d ≤ 17000000)
  | k+1, low, u, d =>
    decide (u+(k+8)*cost 120 ≤ 925000) &&
    smalls.all fun p => decide (p < low) ||
        decide (u+(k+8)*cost p ≤ 925000) || ok k (p+1) (u+cost p) (d*p)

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

theorem may {S : Bag} {k u b : ℕ} (hk : S.card = k+8) (hb : 0 < b)
    (h : ∀ p ∈ S, b ≤ p) (hu : 925000 < u + (1000000:ℚ) * mass S) :
    925000 < u + (k+8)*cost b := by
  have hr := mul_le_mul_of_nonneg_left (cost_up hb) (Nat.cast_nonneg (α:=ℚ) S.card)
  have h1 : 925000 < (u:ℚ) + S.card*(cost b:ℚ) := by linarith only [hu,hr,tail hb h]
  rw [hk] at h1
  exact_mod_cast h1

theorem descend {k low u d : ℕ} {S : Bag} (hs : Primes S)
    (hk : S.card = k+7) (hl : ∀ p ∈ S, low ≤ p) (h3 : 3 ≤ low)
    (hu : 925000 < u + (1000000:ℚ) * mass S) (ht : ok k low u d = true) :
    ∃ T ⊆ S, T.card = 7 ∧ D S * d ≤ D T * 17000000 := by
  induction k generalizing S u d low with
  | zero =>
    exact ⟨S,Subset.rfl,hk,Nat.mul_le_mul_left _ (of_decide_eq_true ht)⟩
  | succ k ih =>
    rw [ok,Bool.and_eq_true] at ht
    have hn := of_decide_eq_true ht.1
    obtain ⟨p,hp,he,hm⟩ := dropOne hs (show S.card = k+7+1 by omega)
    have p3 := le_trans h3 (hl p hp)
    have pp : p < 120 := by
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

theorem odd_block {G : Bag} (hg : Primes G) (hc : G.card = 13)
    (h2 : 2 ∉ G) (hl : 925/1000 < mass G) :
    ∃ T ⊆ G, T.card = 7 ∧ D (G \ T) ≤ 17000000 := by
  have h3 : ∀ p ∈ G, 3 ≤ p := by
    intro p hp
    have a := (hg p hp).two_le
    have b : p ≠ 2 := by rintro rfl; contradiction
    omega
  obtain ⟨T,hs,ht,h⟩ := descend hg hc h3 (by decide) (by norm_num; linarith) small_table
  have h1 : D (G \ T) * D T = D G := prod_sdiff hs
  refine ⟨T,hs,ht,?_⟩
  apply le_of_mul_le_mul_right _ (posD (hg.sub hs))
  rw [h1,mul_comm 17000000]
  simpa using h

end E307.Level14

