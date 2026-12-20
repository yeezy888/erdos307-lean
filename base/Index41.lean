/- Excluding Yicheng Qiao's index-41 candidate for Erdős problem 307.
   Standalone proof. Lean 4.31.0 and mathlib v4.31.0.
   Data: https://github.com/YichengQiao/erdos307-lean/tree/658eb1e6cb684bc5d8566e3a02014aaf78da282d/research/2026-12/computations/squarefree-halves
   Identification: E307.Index41.identify. Main proof: E307.Index41.no_reciprocal_partner.
   The 2221-digit subject need not be proved prime for the two necessary
   integer equalities to be incompatible. No primality test of R is used. -/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.ModEq
import Mathlib.FieldTheory.Finite.Basic

/-! Elementary denominator facts for the prime-set form of Erdős 307. -/

namespace E307
open Finset

abbrev Bag := Finset ℕ
def Primes (A : Bag) := ∀ a ∈ A, Nat.Prime a
def mass (A : Bag) : ℚ := ∑ a ∈ A, 1 / (a : ℚ)
def D (A : Bag) := ∏ a ∈ A, a
def N (A : Bag) := ∑ a ∈ A, D (A.erase a)

variable {A B : Bag}

theorem posD (h : Primes A) : 0 < D A :=
  Finset.prod_pos fun i hi => (h i hi).pos

theorem posD' (h : Primes A) : (0 : ℚ) < D A := by exact_mod_cast posD h

theorem dvdD {p : ℕ} (hp : p ∈ A) : p ∣ D A :=
  Finset.dvd_prod_of_mem (fun x => x) hp

theorem splitD {p : ℕ} (hp : p ∈ A) : D (A.erase p) * p = D A :=
  A.prod_erase_mul (fun x => x) hp

theorem splitMass {p : ℕ} (hp : p ∈ A) :
    mass (A.erase p) + 1 / (p : ℚ) = mass A :=
  A.sum_erase_add (fun x => 1 / (x : ℚ)) hp

theorem mass_nonneg (A : Bag) : 0 ≤ mass A :=
  Finset.sum_nonneg fun i _ => by positivity

theorem ratio (h : Primes A) : (D A : ℚ) * mass A = N A := by
  unfold mass N
  rw [Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have h0 : (0 : ℚ) < a := by exact_mod_cast (h a ha).pos
  rw [mul_one_div, div_eq_iff h0.ne']
  exact_mod_cast (splitD ha).symm

theorem reduced (h : Primes A) : (D A).Coprime (N A) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  apply (h p hp).coprime_iff_not_dvd.mpr
  have he : p.Coprime (D (A.erase p)) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    obtain ⟨hne, hm⟩ := mem_erase.mp hr
    exact (Nat.coprime_primes (h p hp) (h r hm)).mpr hne.symm
  have hm : p ∣ ∑ r ∈ A.erase p, D (A.erase r) := by
    apply Finset.dvd_sum
    intro r hr
    exact dvdD (mem_erase.mpr ⟨(mem_erase.mp hr).1.symm, hp⟩)
  unfold N
  rw [← A.sum_erase_add (fun r => D (A.erase r)) hp, Nat.dvd_add_right hm]
  exact (h p hp).coprime_iff_not_dvd.mp he

theorem exchange (ha : Primes A) (hb : Primes B) (e : mass A * mass B = 1) :
    D B = N A := by
  have eq : N A * N B = D A * D B := by
    have q : (N A : ℚ) * N B = (D A : ℚ) * D B := by
      rw [← ratio ha, ← ratio hb]
      calc
        _ = (D A : ℚ) * D B * (mass A * mass B) := by ring
        _ = _ := by rw [e, mul_one]
    exact_mod_cast q
  apply Nat.dvd_antisymm
  · exact (reduced hb).dvd_of_dvd_mul_right (eq.symm ▸ dvd_mul_left (D B) (D A) :
        D B ∣ N A * N B)
  · apply (reduced ha).symm.dvd_of_dvd_mul_left
    exact eq ▸ dvd_mul_right (N A) (N B)

theorem partsD (A B : Bag) : D (A \ B) * D (A ∩ B) = D A := by
  have hh : A \ B = A \ (A ∩ B) := by ext i; simp
  rw [hh]
  exact Finset.prod_sdiff (inter_subset_left)

theorem partsMass (A B : Bag) : mass (A \ B) + mass (A ∩ B) = mass A := by
  have hh : A \ B = A \ (A ∩ B) := by ext i; simp
  rw [hh]
  exact Finset.sum_sdiff (inter_subset_left)

theorem Primes.sub (h : Primes A) (hb : B ⊆ A) : Primes B :=
  fun p hp => h p (hb hp)

end E307

namespace E307
open Finset

theorem tail {A : Bag} {b : ℕ} (hb : 0 < b) (h : ∀ p ∈ A, b ≤ p) :
    mass A ≤ (A.card : ℚ) * (1 / (b : ℚ)) := by
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro p hp
  exact one_div_le_one_div_of_le (by exact_mod_cast hb) (by exact_mod_cast h p hp)

end E307

/-! Lucas / Pratt prime certificates. All computations below use only
    reduction of natural-number operations, including modular powering. -/
namespace E307.Cert

def modPow (a p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n =>
     let b := modPow a p k (n / 2)
     (b * b * (if n % 2 = 0 then 1 else a)) % p

theorem modPow_spec (a p k n : ℕ) (hn : n < 2^k) :
    (modPow a p k n : ZMod p) = (a : ZMod p)^n := by
  induction k generalizing n with
  | zero =>
      have : n = 0 := by simp at hn; omega
      subst n
      simp [modPow]
  | succ k ih =>
      rw [pow_succ] at hn
      have ht := ih (n/2) (by omega)
      rw [modPow, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ht]
      split_ifs with h
      · rw [Nat.cast_one, mul_one, ← pow_add]
        congr 1
        omega
      · rw [← pow_add, ← pow_succ]
        congr 1
        omega

def PrimeList (l : List ℕ) : Prop := ∀ x ∈ l, Nat.Prime x
theorem nil_primes : PrimeList [] := by simp [PrimeList]

theorem cons_prime {p : ℕ} {l : List ℕ} (hp : Nat.Prime p) (hl : PrimeList l) :
    PrimeList (p :: l) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | ht
  · exact hp
  · exact hl x ht

theorem divisor_mem {q : ℕ} (hq : Nat.Prime q) (l : List ℕ) (hl : PrimeList l)
    (hd : q ∣ l.prod) : q ∈ l := by
  induction l with
  | nil =>
      rw [List.prod_nil] at hd
      exact False.elim (hq.ne_one (Nat.dvd_one.mp hd))
  | cons p l ih =>
      rw [List.prod_cons, hq.dvd_mul] at hd
      apply List.mem_cons.mpr
      rcases hd with h|h
      · exact Or.inl (((Nat.dvd_prime (hl p (by simp))).mp h).resolve_left hq.ne_one)
      · exact Or.inr (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) h)

theorem certify (p a k : ℕ) (l : List ℕ)
    (hb : 1 < p ∧ p < 2^k) (hf : l.prod = p-1) (hl : PrimeList l)
    (h1 : modPow a p k (p-1) = 1)
    (h2 : l.all (fun q => modPow a p k ((p-1) / q) % p != 1) = true) : Nat.Prime p := by
  apply lucas_primality p (a : ZMod p)
  · rw [← modPow_spec a p k (p-1) (by omega), h1, Nat.cast_one]
  · intro q hq hd
    rw [← hf] at hd
    have mem := divisor_mem hq l hl hd
    have hn := List.all_eq_true.mp h2 q mem
    have hlt : (p-1) / q < 2^k :=
      (Nat.div_le_self _ _).trans_lt (by omega)
    rw [← modPow_spec a p k _ hlt]
    intro h
    have hh : modPow a p k ((p-1) / q) % p = 1 % p :=
      (ZMod.natCast_eq_natCast_iff' _ 1 p).mp (by simpa using h)
    rw [Nat.mod_eq_of_lt hb.1] at hh
    simp [hh] at hn

end E307.Cert

/-! Extract a small prime from a prescribed (possibly very large) divisor.
    No factorization of R or of the complementary factor is assumed. -/
namespace E307
open Finset
set_option maxHeartbeats 2000000

theorem partitionN {Q T : Bag} (hq : Primes Q) (ht : T ⊆ Q) :
    N Q = D (Q \ T) * N T + D T * N (Q \ T) := by
  have h1 := partsD Q T
  have h2 := partsMass Q T
  have h3 : Q ∩ T = T := by
    ext p
    exact ⟨fun h => (mem_inter.mp h).2,fun h => mem_inter.mpr ⟨ht h,h⟩⟩
  rw [h3] at h1 h2
  have h4 : (N Q : ℚ) = D (Q \ T) * (N T : ℚ) + D T * (N (Q \ T) : ℚ) := by
    rw [← ratio hq,← ratio (hq.sub ht),← ratio (hq.sub (sdiff_subset : Q \ T ⊆ Q)),
        ← h1, ← h2, Nat.cast_mul]
    ring
  exact_mod_cast h4

theorem recover_block {Q : Bag} {R C : ℕ} (hq : Primes Q)
    (hRC : Nat.Coprime R C) (he : D Q = R*C) :
    ∃ T : Bag, T ⊆ Q ∧ D T = R ∧ D (Q \ T) = C := by
  let T := Q.filter (fun p => p ∣ R)
  have ht : T ⊆ Q := filter_subset _ _
  have hd : D (Q \ T)*D T = R*C := by
    have h3 : Q ∩ T = T := by
      ext p
      exact ⟨fun h => (mem_inter.mp h).2,fun h => mem_inter.mpr ⟨ht h,h⟩⟩
    rw [← he,← partsD Q T,h3]
  have htC : Nat.Coprime (D T) C := by
    apply Nat.coprime_prod_left_iff.mpr
    exact fun p hp => hRC.coprime_dvd_left (mem_filter.mp hp).2
  have hR : Nat.Coprime R (D (Q \ T)) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hp
    apply Nat.Coprime.symm
    exact (hq p hm).coprime_iff_not_dvd.mpr fun h => hn (mem_filter.mpr ⟨hm,h⟩)
  have hd1 : D T ∣ R := htC.dvd_of_dvd_mul_right (by rw [← hd]; exact dvd_mul_left _ _)
  have hd2 : R ∣ D T := hR.dvd_of_dvd_mul_left (by rw [hd]; exact dvd_mul_right _ _)
  have htR := Nat.dvd_antisymm hd1 hd2
  refine ⟨T,ht,htR,?_⟩
  rw [← htR, mul_comm (D T) C] at hd
  exact Nat.eq_of_mul_eq_mul_right (posD (hq.sub ht)) hd

/-- If the complementary product is C, the derivative of the R block
    must be congruent to n. A small reciprocal mass cannot meet the residue. -/
theorem forced_divisor {Q : Bag} {R C B n k : ℕ} (hq : Primes Q)
    (hRC : Nat.Coprime R C) (he : D Q = R*C)
    (hc : N Q ≡ C*n [MOD R]) (hn : n < R) (hb : 0 < B)
    (hsize : R < B^(k+1)) (hmiss : k*R < n*B) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ R ∧ p ≤ B := by
  obtain ⟨T,ht,hr,hd⟩ := recover_block hq hRC he
  have hx := partitionN hq ht
  rw [hr,hd] at hx
  have he1 : C * N T ≡ C*n [MOD R] := by
    rw [hx] at hc
    simpa only [Nat.ModEq,Nat.add_mod,Nat.mul_mod_right,add_zero,Nat.mod_mod] using hc
  have he2 := Nat.ModEq.cancel_left_of_coprime hRC he1
  have he3 : n ≤ N T := by
    change N T % R = n % R at he2
    rw [Nat.mod_eq_of_lt hn] at he2
    exact he2.symm.trans_le (Nat.mod_le _ _)
  by_contra he4
  have hl : ∀ p ∈ T, B ≤ p := by
    intro p hp
    exact le_of_not_gt (fun h => he4 ⟨p,hq p (ht hp),hr ▸ dvdD hp,h.le⟩)
  have hpow : B^T.card ≤ R := by rw [← hr]; exact T.pow_card_le_prod (fun p => p) B hl
  have ht' : T.card ≤ k := by
    by_contra! h
    exact (not_le_of_gt hsize) ((Nat.pow_le_pow_right hb (show k+1 ≤ T.card by omega)).trans hpow)
  have hle := tail hb hl
  rw [mul_one_div, le_div_iff₀ (by exact_mod_cast hb : (0 : ℚ) < B)] at hle
  have hle' : N T * B ≤ k*R := by
    have ht'' : (T.card : ℚ) ≤ k := by exact_mod_cast ht'
    have hh := mul_le_mul_of_nonneg_left (hle.trans ht'') (posD' (hq.sub ht)).le
    rw [← mul_assoc,ratio (hq.sub ht),hr,mul_comm (R : ℚ)] at hh
    exact_mod_cast hh
  exact (not_le_of_gt hmiss) ((Nat.mul_le_mul_right B he3).trans hle')

end E307

namespace E307
open Cert

/-- A short order certificate gives a simultaneous lower bound on all
    prime factors of R. No primality assumption on R is made. -/
theorem factor_order {R t L k : ℕ} (hL : Nat.Prime L)
    (hc : Nat.Coprime t R) (hk : L < 2^k)
    (hpow : modPow (t+1) R k L = 1)
    {p : ℕ} (hp : Nat.Prime p) (hd : p ∣ R) : L < p := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  letI : Fact (Nat.Prime L) := ⟨hL⟩
  have he : (t+1)^L ≡ 1 [MOD R] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_pow,← modPow_spec (t+1) R k L hk,hpow]
  have hpw : ((↑(t+1 : ℕ) : ZMod p))^L = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff ((t+1)^L) 1 p).mpr (he.of_dvd hd)
    rwa [Nat.cast_pow,Nat.cast_one] at h
  have hne : (↑(t+1 : ℕ) : ZMod p) ≠ 1 := by
    intro h
    rw [Nat.cast_add,Nat.cast_one,add_eq_right] at h
    have hd' := (ZMod.natCast_eq_zero_iff t p).mp h
    exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hd' hd)
  have hn : (↑(t+1 : ℕ) : ZMod p) ≠ 0 := by
    intro h
    rw [h,zero_pow hL.ne_zero] at hpw
    exact zero_ne_one hpw
  have ho : orderOf (↑(t+1 : ℕ) : ZMod p) = L := orderOf_eq_prime_iff.mpr ⟨hpw,hne⟩
  have hs := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (p := p) hn)
  rw [ho] at hs
  have h := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hs
  exact lt_of_le_of_lt h (Nat.sub_lt hp.pos (by decide))

theorem order_obstruction {Q : Bag} {R C n L k t j : ℕ}
    (hq : Primes Q) (hRC : Nat.Coprime R C) (he : D Q = R*C)
    (hc : N Q ≡ C*n [MOD R]) (hn : n < R)
    (hsize : R < L^(j+1)) (hmiss : j*R < n*L)
    (hL : Nat.Prime L) (ht : Nat.Coprime t R)
    (hk : L < 2^k) (hpow : modPow (t+1) R k L = 1) : False := by
  obtain ⟨p,hp,hd,hb⟩ := forced_divisor hq hRC he hc hn hL.pos hsize hmiss
  exact (not_lt_of_ge hb) (factor_order hL ht hk hpow hp hd)

end E307

/-! Qiao's index 41, read from the numerical input by means
    of the published file hashes. Neither the ECPP proof of Y nor the large
    trial-division computation is needed by exclude_index41. -/
namespace E307.Index41
open Finset Cert
set_option maxRecDepth 64000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096

theorem node3181 : Nat.Prime 3181 :=
  certify 3181 7 12 [2, 2, 3, 5, 53]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 5) (cons_prime (by decide +kernel : Nat.Prime 53) nil_primes)))))
    (by decide +kernel) (by decide +kernel)

theorem node940993 : Nat.Prime 940993 :=
  certify 940993 23 20 [2, 2, 2, 2, 2, 2, 3, 13, 13, 29]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 13) (cons_prime (by decide +kernel : Nat.Prime 13) (cons_prime (by decide +kernel : Nat.Prime 29) nil_primes))))))))))
    (by decide +kernel) (by decide +kernel)

theorem node23780775097 : Nat.Prime 23780775097 :=
  certify 23780775097 10 35 [2, 2, 2, 3, 3, 3, 3, 3, 13, 940993]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 13) (cons_prime node940993 nil_primes))))))))))
    (by decide +kernel) (by decide +kernel)

theorem node5749145064350333 : Nat.Prime 5749145064350333 :=
  certify 5749145064350333 2 53 [2, 2, 19, 3181, 23780775097]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 19) (cons_prime node3181 (cons_prime node23780775097 nil_primes)))))
    (by decide +kernel) (by decide +kernel)

def subject : ℕ := 1004018011069606595079729200766482863997808431975906190534094092721755040292905447994067605408645402711143247813594905941539762891818201095588678834288347545133016027594874460038049804404967820528101802790718435593563485650328712169766955534012121786491136874210088642311536030521199582735660303263033919708085626871970014825000383566635306715672968846785932571144091758500379553894081604865624645851132745930101023383532166977519942421284077444511523406157573727401672016915848033472836992527756291706635001313819948071200289973505465093968785168149424478424118706622171986783424363107550806350723862567289352629233930382119795519674478480938711241761063984138640135129126775590074764630351656396531576722019052568440042484487681658971773451811457684148105793024996337251831678964757758804726516647985326591854247669605209639403589552009971969987939946791254324937920218431936745405869000602266828802570848293598360195684956119922817967503658787948883349400088172038366383802923532891524225615922503714295029924906153613655495827444189337797215807842111098216556184774939751859667074531523419325135933975360208364588697325478880491093407337719621736559022148359427986249642218913231462717157063491647387342805329098422222036019023706869227456390784696637550835634379456597852343767758525186438931676771311971193117316101594177270577194663700308851000952274192205251876517000957403183691761647863326929389500818443685989422279874858900143751005114294424493648342448220684337063147564779904611133033506619568764422091062016062579481226934273483629143562994210243638975183389505393259175847770422323714852207010576384457644414173285603174709599080052512028792012588898219069010539764584488553828433643571160217928932483536303448921262265749373012464517489790864389324719154972668590842533753944029350040267639173946393931764833075139136961427688908241912887453456402119294721346071839921869804424307096819347260715473504806211684296938454297969654661200859278756036107336705219501154199928635116500970052238171092916134760329961511090023501666977998642167877104991743712433802808077697940422425565420138082347707183987170489895276136818819720442812905612030975166241858041396795231759099606907164620818443369527895555592443
def parameter : ℕ := 448111149397023281670591009960355980099416095382006681617830053594419908679137595461495114670804922676198732185349790468703274846540067888149906430703043453343039486967782716100961382056349094038095663567845874998098234676918086332281817019158695891966968159666333649394131744854896886783575933341278427779497909015220982972445523862817213570556322668969856911534436369460782525307141904725326464422205089932128614087694983193326389724885164468981374751600210948638944961767434470197784504232733679868220046122307861128837324691438492875795191153308299323938171306810764820068047552291855913690104432880493641277513980323761286585383919561657550628935901362841777897267997047557560377710463206245893572571193221716624929531524746244725808007477143809055242552906188199119723641971807844940979051502293622100208933039488907213167525720892234149492412210694559633812635585896052519533768389652254750265140718826732634697490740690916833975843620708223671365715846262732087733529914491075280997241468044260223676549117225423082618387597698409974342419329681720663959689348898144692730962665076705679777254410122683
def left : Bag := {2, 3, subject}
def residual : ℕ := 44573374774338386125878377301260203059196018372177885464558989824435654047482183304207651528023523261242334752735269299075631590608261372742174750246349134753337164672236340773822815530760152069514998637998613190520743990521274148829257447781518114746628672866077298379392623353323652952855269384095623211503366996522246322865274592425172119899964061104039139854310035648283808141004743736778024584294537572465393423800442606063778574683236737941531162234082225711394645871429626613743642196928748939243677289351783999908578652567108375757067090476129837752545600011267934536973493356016802079157360439398341583707748061802616877895699266082762811288309077232457345981488329442043560180421736507479535406013476430168005612382320346074609141681879670638743132961299123724037745759210344422467866911756950171832763582198797440489189620887
def complement : ℕ := 112625307838216013600949704166201078974020034681931353650034478781677948310570559675820733631612762245530070492913300738444630911946485497024655648418614872616084655084788435610006435193847196196387119349200422886173660475928614829201688789071063816966525056620684145180270775203186399739728704803153854868564128106069401099331999063972880714561157440685530554513630618044176198814298622994084118142182067506189658059778508454414524521629049949347716750159412116766222058643124195513821708159539844952840794114809383132053592663478393625509632367189115827258269947441717905548260026391939454145295264224877107992458356810038542595292926784661152943388922627647511491346596259083400178475285270749343492709604628885451190171527969766396610114311989617530891394723263741372155951053618200246273457329276512898654662116375992674866305211067344487232201538230711093510392716382287327730136674270208792321535754454696341064368826241637597924938753872380037318761137979563278527290571554296314994519207250516442117407297474982903215384235248113021230389927058303984498403156722490565273135120575959615533551483228485835470961874200926258678801358973139557601469514311269979888126723362815984085189439144217711512495346827097146435819414372314424095038071618628118559064194999001616272683913685289555932626860893105798072204083554777238722223180142824487559077630267866936961089036242427737883
def required : ℕ := 469021643150471793365952425531815000597041207608456979260624007019763613487387886114834294236306139614121762073639256219299543430896431830140862064597971986599165670333088488105026630143849868586069457280975526894642386762449952437157239640307639820228722193894703168641660497982945142916563202722947114693699668170515988614804058723534249824211101683576652373434336114457405741521148505145112952794797395119610636805143131233336122266016195106108886919528086973623750448947575048499532994348093476049225349853348919199042725744009081190167943633776194325640233805965228607827844098983614371893615450522499940585524985615646743090290757503637324186384706333911307516752891296369413322499726595619949152881010160790626169305611560511519011497466340713089044906932915691111864610404298695243221229671761938223742166986323783
def witnessMinusOne : ℕ := 28040416344452632589078781461280045680577987147975962221637066717213014017320147709393145004003956202779685965886076107630211316969474690408019192417234625583024527458963558308312899914796818013592819444230779497390055741913567995399167692451235259516379494040022294501918660397232994576563788098243204962619126248041294107216652094113518406329260833181234991414433947932991369096620701516867354372932114797428860839999730309792981801848857507731732992866886858736991136937788281393870243211350293295951915645295943688124223654960602996191130504109790582232801926536621619531228490900474248343807910079884659142828182758537616003527811652416776596648318285410834531825090094021420704170918847829594569006955975325584179603307286865553279181824831947212771194768950866283881648842267029382935578744314784188530536368673855082809110378537

theorem identify : subject + 2 = 5 * parameter^2 ∧
    parameter = 507915832575263441996753813316148310426460233971865598723765913798478465580115488286334256608535559553369051191893202564072147974867156712737327725658291195077201891979341707661779234714568687021075236557756367826478599025151014693960592160882046835944494629352511813798590309564028390265404426117310585644839664128897404420182587850302389359876113081424957934173422313749944201260571204896922947640923317671060333041304145100415232595299447290828599955894771315343220690356442591118645283577862158307384998853041713037843299450717043606557126077105339282993482712895079395415833401810131158157738650658789287308675300408747478823018965559292299932246043029971342356254536818966542814488702667456775248431611552622992608567561380396362220399973679337109088376054695839331233592097452729470780588283585903578662431289337840510410766247124796800364186784191338314686909690490988190294357012601270086531996368442892746942904505433574697944524449128279787846460676802684280460284337116009636632426530455281147115428426853603445706156835969238242400710989816331039351830485818775610257279975462474673046142949877 + 41 * 10917152038157268737282786735293654433877795979220361366319665553185888541794084877395336107663326515040130808150192616247297626794273188571638270804326467369462494757946423765690234215161817691489624105641173625128579416533974032136289181146288142564171308903341003355617881818178850204714890949150271151069587057343709404098179055486997833687718208680205657404884462125537380026972715451717793694501565039377013506211065342639657914446094268821720637844983321398136627831148244575772338023150141895363723442035483400385353204682628678833869122615394975235492142051167554650551993143659653232486504737313045170492812317642744856257582941368250203146430617556385525729554695383868142314535963501913092617628331955219559437145297191812913311879930978773613011330003256177570546545846594931988006607658781370649518795321940716406271096454758764699806049363667519402388992102574671496182293479015938540941676157519261998793849663060567299460953567295009550679741111851936669587064150096567594161196134483047378766675336550475101772718069815627709756551675412300802935061424690876027334277685396175734248982126166 ∧
    5 * parameter = residual * ([7, 17, 23, 31, 41, 47, 59, 67, 79, 83, 101, 103, 113, 127, 139, 149, 163, 167, 179, 193, 197, 223, 227, 233, 241, 263, 271, 277, 293, 307, 313, 331, 349, 359, 367, 383, 397, 401, 419, 433, 439, 457, 461, 467, 491, 503, 521, 523, 557, 563, 577, 587, 601, 613, 617, 631, 647, 659, 661, 683, 701, 709, 733, 739, 757, 761, 787, 797, 821, 823, 829, 857, 863, 881, 883, 907, 929, 937, 947, 971, 977, 997, 1013, 1019, 1031, 1049, 1051, 1063, 1091, 1097, 1103, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 2179, 26820841] : List ℕ).prod + 2 := by
  decide +kernel

/-- The specified product and numerator are incompatible, even before
    assuming anything about primality of the 2221-digit left-hand entry. -/
theorem no_partner (Q : Bag) (hq : Primes Q) (hD : D Q = 5*subject+6)
    (hN : N Q = 6*subject) : False := by
  apply order_obstruction (R := residual) (C := complement) (n := required)
    (L := 5749145064350333) (k := 53) (t := witnessMinusOne) (j := 53) hq
  · decide +kernel
  · rw [hD]; decide +kernel
  · rw [hN]; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact node5749145064350333
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem values : N left = 5 * subject + 6 ∧ D left = 6 * subject := by
  decide +kernel

/-- Direct statement for the rational number, even without any
    primality hypothesis on the 2221-digit integer. -/
theorem no_reciprocal_partner (Q : Finset ℕ) (hq : ∀ q ∈ Q, Nat.Prime q) :
    (1/2 + 1/3 + 1/(subject : ℚ)) * (∑ q ∈ Q, 1 / (q : ℚ)) ≠ 1 := by
  intro h
  change (1/2 + 1/3 + 1/(subject : ℚ)) * mass Q = 1 at h
  have hs : 0 < (subject : ℚ) := by
    exact_mod_cast (by decide +kernel : 0 < subject)
  have he : 6 * (subject : ℚ) * (1/2 + 1/3 + 1/(subject : ℚ)) = 5*subject+6 := by
    field_simp
    ring
  have hq' : (5*(subject : ℚ)+6) * N Q = (6*(subject : ℚ)) * D Q := by
    rw [← ratio hq, ← he]
    calc
      _ = 6 * (subject : ℚ) * D Q * ((1/2 + 1/3 + 1/(subject : ℚ)) * mass Q) := by ring
      _ = _ := by rw [h,mul_one]
  have eq : (5*subject+6)*N Q = (6*subject)*D Q := by exact_mod_cast hq'
  have cop : Nat.Coprime (5*subject+6) (6*subject) := by decide +kernel
  have hd : D Q = 5*subject+6 := by
    apply Nat.dvd_antisymm
    · exact (reduced hq).dvd_of_dvd_mul_right
        (eq.symm ▸ dvd_mul_left (D Q) (6*subject) : D Q ∣ (5*subject+6)*N Q)
    · exact cop.dvd_of_dvd_mul_left (eq ▸ dvd_mul_right (5*subject+6) (N Q))
  apply no_partner Q hq hd
  rw [← hd,mul_comm (6*subject)] at eq
  exact Nat.eq_of_mul_eq_mul_left (posD hq) eq

/-- All finite right sets of primes are excluded, regardless of size. -/
theorem exclude_index41 (Q : Finset ℕ) (hq : ∀ q ∈ Q, Nat.Prime q) :
    (∑ p ∈ left, 1 / (p : ℚ)) * (∑ q ∈ Q, 1 / (q : ℚ)) ≠ 1 := by
  have h : (∑ p ∈ left, 1 / (p : ℚ)) = 1/2 + 1/3 + 1/(subject : ℚ) := by
    unfold left
    rw [sum_insert (by decide +kernel : (2 : ℕ) ∉ ({3,subject} : Finset ℕ)),
        sum_insert (by decide +kernel : (3 : ℕ) ∉ ({subject} : Finset ℕ)), sum_singleton]
    rw [← add_assoc]
    norm_num
  rw [h]
  exact no_reciprocal_partner Q hq

end E307.Index41
#print axioms E307.Index41.identify
#print axioms E307.Index41.no_partner
#print axioms E307.Index41.no_reciprocal_partner
#print axioms E307.Index41.exclude_index41
