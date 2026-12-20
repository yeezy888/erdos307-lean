import Reference

/-! Small prime envelopes for an eleven by fifty split. -/
namespace E307.Level11
open Finset
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

theorem cap61 {S : Bag} (hs : Primes S) (hc : S.card = 61) (hl : ∀ p ∈ S, 3 ≤ p) :
    mass S < 2 := by
  obtain ⟨hr, _, he⟩ := pool_sound (lo := 3) (hi := 307) (k := 61)
    (d := 1021889879002577241128694015446402028114295594336276620434680680247645152779050168635076978457795677177160364418979713605)
    (n := 1545971630339819360864650585006176222805983202702161956290165792812172217394584786360452345271961159493584546348832604701)
    (by decide) (by decide +kernel)
  have h := cut (lo := 3) (hi := 307) (by decide) (by decide) hs hl
  rw [hc, hr] at h
  norm_num at h he
  linarith only [h, he]

theorem cap58 {S : Bag} (hs : Primes S) (hc : S.card = 58) :
    mass S < 19987401/10000000 := by
  obtain ⟨hr, _, he⟩ := pool_sound (lo := 2) (hi := 277) (k := 58)
    (d := 316660540451402206051523961799780143689087330537799173695893334666158783075592938409825136155637880209438531070)
    (n := 632922102284802030608735614303171023883353726199065754232874723702048629323675218406677909479222722729203736409)
    (by decide) (by decide +kernel)
  have h := cut (lo := 2) (hi := 277) (by decide) (by decide) hs (fun p hp => (hs p hp).two_le)
  rw [hc, hr] at h
  norm_num at h he
  linarith only [h, he]

theorem cap59 {S : Bag} (hs : Primes S) (hc : S.card = 59) :
    mass S < 2002351/1000000 := by
  obtain ⟨hr, _, he⟩ := pool_sound (lo := 2) (hi := 281) (k := 59)
    (d := 87714969705038411076272137418539099801877190558970371113762453702525982911939243939521562715111692818014473106390)
    (n := 175636082873341564684671289123778153759378069487679013096202191800133629105733628437059606061900332076198873516363)
    (by decide) (by decide +kernel)
  have h := cut (lo := 2) (hi := 281) (by decide) (by decide) hs (fun p hp => (hs p hp).two_le)
  rw [hc, hr] at h
  norm_num at h he
  linarith only [h, he]

theorem cap60 {S : Bag} (hs : Primes S) (hc : S.card = 60) :
    mass S < 200591/100000 := by
  obtain ⟨hr, _, he⟩ := pool_sound (lo := 2) (hi := 283) (k := 60)
    (d := 24647906487115793512432470614609487044327490547070674282967249490409801198254927547005559122946385681862066942895590)
    (n := 49441454257114018087468904381200200306187114716596773051146578349540075761623088834753270866109105006229897931204393)
    (by decide) (by decide +kernel)
  have h := cut (lo := 2) (hi := 283) (by decide) (by decide) hs (fun p hp => (hs p hp).two_le)
  rw [hc, hr] at h
  norm_num at h he
  linarith only [h, he]

theorem big50 {Q : Bag} (hq : Primes Q) (hc : Q.card = 50) (hl : ∀ p ∈ Q, 3 ≤ p) :
    2^310 < D Q := by
  let R := pool 3 239
  obtain ⟨hr, hd, _⟩ := pool_sound (lo := 3) (hi := 239) (k := 50)
    (d := 2222618092636092719084620397145656278716111321363591904513225719352080051739800400216014732135)
    (n := 3270186142533416272954517246452563303767371677694865748546668451507632546179779999031502524172)
    (by decide) (by decide +kernel)
  have hv : (R \ Q).card = (Q \ R).card := by
    have h := card_sdiff_add_card_inter R Q
    have h' := card_sdiff_add_card_inter Q R
    change R.card = _ at hr
    rw [inter_comm,hr] at h
    omega
  have h1 : D (R \ Q) ≤ 239^(R \ Q).card := by
    apply prod_le_pow_card
    exact fun _ hp => (fits (lo := 3) (hi := 239) (mem_sdiff.mp hp).1).2.le
  have h2 : 239^(Q \ R).card ≤ D (Q \ R) := by
    apply pow_card_le_prod
    intro p hp
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hp
    exact le_of_not_gt (fun h => hn (covers (hq p hm) (hl p hm) h))
  have h3 : 2^310 < D R := by rw [show D R = _ from hd]; norm_num
  refine h3.trans_le ?_
  rw [← partsD R Q, ← partsD Q R, inter_comm]
  rw [hv] at h1
  exact Nat.mul_le_mul_right _ (h1.trans h2)

end E307.Level11

