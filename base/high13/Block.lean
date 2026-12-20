import Front
import Dyadic

/-! A bound using the mass on the sixty-element union. -/
namespace E307.Level13
open Finset
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096


theorem loss {F T : Bag} (hF : Primes F) (hc : F.card = 60) (hs : T ⊆ F)
    (hl : 2-1/10^7 ≤ mass F) :
    (∑ p ∈ T, penalty p) ≤ 8/241 - 24494/10^6 := by
  obtain ⟨hr,_,he⟩ := pool_sound (lo := 2) (hi := 241) (k := 52)
    (d := 1062411448280052319722448549835623701226301211611796930357321893850294264731624591303255041960530)
    (n := 2098799936456271323771652759516428422371386490386771476792994918184499649543226735989117756998751)
    (by decide) (by decide +kernel)
  let E := T.filter (fun p => 241 ≤ p)
  have hE : E ⊆ F := (filter_subset _ _).trans hs
  have hA : Primes (F \ E) := hF.sub sdiff_subset
  have hB := cut (lo:=2) (hi:=241) (by decide) (by decide) hA (fun p hp => (hA p hp).two_le)
  have hC : ((F \ E).card:ℚ) + E.card = 60 := by
    have hec : (F \ E).card + E.card = 60 := by
      rw [card_sdiff_of_subset hE]
      have := card_le_card hE
      omega
    exact_mod_cast hec
  have hsum : (∑ p ∈ T, penalty p) = (E.card:ℚ)*(1/241) - mass E := by
    unfold penalty
    rw [← sum_filter, sum_sub_distrib,sum_const,nsmul_eq_mul]; rfl
  have ha : mass (F \ E) + mass E = mass F := sum_sdiff hE
  rw [hr] at hB
  norm_num at hB he
  linarith only [he,hB,hC,hsum,ha,hl]

def M : ℚ := (8+279/5*(8/241 - 24494/10^6))/8

theorem prod8 {T : Bag} (hc : T.card = 8)
    (hl : ∀ p ∈ T, p < 797) (hp : (∑ p ∈ T, penalty p) ≤ 8/241 - 24494/10^6) :
    (D T:ℚ)*72000 < 92/100 * 2^85 := by
  have h1 : (D T:ℚ) ≤ 241^8 * (∏ p ∈ T, weight p)^8 := by
    unfold D
    rw [Nat.cast_prod,← Finset.prod_pow,show (241:ℚ)^8 = ∏ _p ∈ T, (241:ℚ) by rw [Finset.prod_const,hc],← Finset.prod_mul_distrib]
    exact prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun p h => point (hl p h))
  have h2 : (∏ p ∈ T, weight p) ≤ M^8 := by
    have h3 := dyadic weight weight_pos 3 T hc
    norm_num at h3
    refine h3.trans ?_
    have hn : 0 ≤ ∑ p ∈ T, weight p := sum_nonneg fun i _ => weight_pos i
    apply pow_le_pow_left₀ (by positivity)
    unfold weight M
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,hc,← Finset.mul_sum]
    norm_num
    linarith only [hp]
  have h4 := pow_le_pow_left₀ (prod_nonneg (fun i _ => weight_pos i)) h2 8
  have h5 : (241:ℚ)^8 * (M^8)^8 * 72000 < 92/100 * 2^85 := by
    unfold M
    norm_num
  linarith only [h1,h4,h5]

end E307.Level13

