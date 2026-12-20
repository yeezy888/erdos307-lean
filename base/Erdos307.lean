/- Partial results for Erdős problem 307. Lean 4.31.0, mathlib v4.31.0.
   No external computation is relied on by the unconditional results.
   See README.md for precise statements and source credits. -/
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
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Factorial.Basic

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

theorem separated (ha : Primes A) (hb : Primes B) (e : mass A * mass B = 1) :
    Disjoint A B := by
  apply disjoint_left.mpr
  intro p hpa hpb
  have hp := dvdD hpb
  rw [exchange ha hb e] at hp
  exact (ha p hpa).coprime_iff_not_dvd.mp (Nat.coprime_prod_left_iff.mp (reduced ha) p hpa) hp

theorem parity (hodd : D A % 2 = 1) : N A % 2 = A.card % 2 := by
  have he : ∀ r ∈ A, D (A.erase r) % 2 = 1 := by
    intro r hr
    rw [← splitD hr, Nat.mul_mod] at hodd
    by_contra! hf
    have h0 : D (A.erase r) % 2 = 0 := by omega
    simp [h0] at hodd
  unfold N
  rw [Finset.sum_nat_mod, Finset.sum_congr (s₂ := A) (g := fun _ => 1) rfl he]
  simp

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

/-! A prime-covering list, a rational sum evaluator, and the exchange inequality.
    Only coverage of the primes is used. The sieve itself need not be complete. -/

namespace E307
open Finset

def screen (n : ℕ) : Bool :=
  [2,3,5,7,11,13,17,19,23,29,31,37].all (fun d => decide (d = n) || n % d != 0)

def candidates (lo hi : ℕ) : List ℕ :=
  (List.range hi).filter fun n => decide (lo ≤ n) && screen n

def pool (lo hi : ℕ) : Bag := (candidates lo hi).toFinset

theorem fits {p lo hi : ℕ} (h : p ∈ pool lo hi) : lo ≤ p ∧ p < hi := by
  simp only [pool, List.mem_toFinset, candidates, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.2.1, h.1⟩

theorem covers {p lo hi : ℕ} (hp : Nat.Prime p) (hl : lo ≤ p) (hu : p < hi) :
    p ∈ pool lo hi := by
  simp only [pool, List.mem_toFinset, candidates, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hu, hl, ?_⟩
  unfold screen
  apply List.all_eq_true.mpr
  intro d hd
  by_cases he : d = p
  · simp [he]
  have h1 : d ≠ 1 := by
    intro h
    subst d
    simp at hd
  have h0 : p % d ≠ 0 := fun h =>
    ((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)).elim h1 he
  simp [h0]

def tally : List ℕ → ℕ × ℕ
  | [] => (1, 0)
  | p :: l => let r := tally l; (p * r.1, r.1 + p * r.2)

theorem tally_sound (l : List ℕ) (hn : l.Nodup) (hp : ∀ i ∈ l, 0 < i) :
    D l.toFinset = (tally l).1 ∧
    ((tally l).1 : ℚ) * mass l.toFinset = (tally l).2 := by
  induction l with
  | nil => simp [tally, D, mass]
  | cons p l ih =>
    obtain ⟨hne, ht⟩ := List.nodup_cons.mp hn
    have h0 : (0 : ℚ) < p := by exact_mod_cast hp p (by simp)
    obtain ⟨hd, hn'⟩ := ih ht (fun i hi => hp i (by simp [hi]))
    have hpm : p ∉ l.toFinset := by simpa using hne
    change D (p :: l).toFinset = p * (tally l).1 ∧
      ((p * (tally l).1 : ℕ) : ℚ) * mass (p :: l).toFinset =
      (((tally l).1 + p * (tally l).2 : ℕ) : ℚ)
    rw [List.toFinset_cons]
    constructor
    · unfold D at hd ⊢
      rw [prod_insert hpm, hd]
    · unfold mass at hn' ⊢
      rw [sum_insert hpm]
      push_cast
      rw [← hn']
      field_simp

theorem pool_sound {lo hi k d n : ℕ} (hl : 0 < lo)
    (check : ((candidates lo hi).length, tally (candidates lo hi)) = (k,d,n)) :
    (pool lo hi).card = k ∧ D (pool lo hi) = d ∧ (d : ℚ) * mass (pool lo hi) = n := by
  have hn : (candidates lo hi).Nodup := List.nodup_range.filter _
  have hp : ∀ i ∈ candidates lo hi, 0 < i := by
    intro i hi'
    exact hl.trans_le (fits (lo := lo) (hi := hi) (List.mem_toFinset.mpr hi')).1
  obtain ⟨hc, ht⟩ := Prod.mk.inj check
  obtain ⟨hd, hm⟩ := tally_sound _ hn hp
  rw [ht] at hd hm
  exact ⟨(List.toFinset_card_of_nodup hn).trans hc, hd, hm⟩

theorem cut {lo hi : ℕ} (hlo : 0 < lo) (hhi : 0 < hi)
    {A : Bag} (ha : Primes A) (hal : ∀ p ∈ A, lo ≤ p) :
    mass A ≤ mass (pool lo hi) +
      ((A.card : ℚ) - (pool lo hi).card) * (1 / (hi : ℚ)) := by
  let R := pool lo hi
  have hhi' : (0 : ℚ) < hi := by exact_mod_cast hhi
  have hL : mass (A \ R) ≤ ((A \ R).card : ℚ) * (1 / (hi : ℚ)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hp
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hp
    have he : hi ≤ p := le_of_not_gt (fun h => hn (covers (ha p hm) (hal p hm) h))
    exact one_div_le_one_div_of_le hhi' (by exact_mod_cast he)
  have hR : ((R \ A).card : ℚ) * (1 / (hi : ℚ)) ≤ mass (R \ A) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hp
    obtain ⟨he, ht⟩ := fits (mem_sdiff.mp hp).1
    exact one_div_le_one_div_of_le (by exact_mod_cast hlo.trans_le he)
      (by exact_mod_cast ht.le)
  have c1 : ((A \ R).card : ℚ) + (A ∩ R).card = A.card := by
    exact_mod_cast card_sdiff_add_card_inter A R
  have c2 : ((R \ A).card : ℚ) + (R ∩ A).card = R.card := by
    exact_mod_cast card_sdiff_add_card_inter R A
  have s2 := partsMass R A
  rw [inter_comm R A] at c2 s2
  change mass A ≤ mass R + ((A.card : ℚ) - R.card) * (1 / (hi : ℚ))
  rw [← c1, ← c2]
  linarith only [hL, hR, partsMass A R, s2]

theorem tail {A : Bag} {b : ℕ} (hb : 0 < b) (h : ∀ p ∈ A, b ≤ p) :
    mass A ≤ (A.card : ℚ) * (1 / (b : ℚ)) := by
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro p hp
  exact one_div_le_one_div_of_le (by exact_mod_cast hb) (by exact_mod_cast h p hp)

end E307

/-! Generated by generate.py, verified by reduction in the Lean kernel. -/
namespace E307
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096

def M := pool 7 1289

def Upper (s : ℚ) (scale cap : ℕ) : Prop :=
  ∃ c k : ℕ, c ≤ cap ∧ 0 < (c : ℚ) * (5 * s - 6) - k ∧
    (c : ℚ) * (5 * s - 6) - k ≤ 1 / (scale : ℚ)

private theorem verify_upper {d n c k scale cap : ℕ} {s : ℚ}
    (hm : (d : ℚ) * s = n) (hd : 0 < d) (hs : 0 < scale)
    (hc : c ≤ cap) (hl : (6*c+k)*d < c*5*n)
    (hu : scale * (c*5*n) ≤ scale * ((6*c+k)*d) + d) :
    Upper s scale cap := by
  refine ⟨c,k,hc,?_ ,?_⟩
  · have a : (0 : ℚ) < d := by exact_mod_cast hd
    apply pos_of_mul_pos_right _ a.le
    have b : (6*(c : ℚ)+k)*d < (c : ℚ)*5*n := by exact_mod_cast hl
    rw [← hm] at b
    linarith only [b]
  · have a : (0 : ℚ) < d := by exact_mod_cast hd
    have t : (0 : ℚ) < scale := by exact_mod_cast hs
    apply (le_div_iff₀ t).mpr
    apply (mul_le_mul_iff_right₀ a).mp
    have b : (scale : ℚ)*(c*5*(n : ℚ)) ≤
        (scale : ℚ)*((6*(c : ℚ)+k)*d) + d := by exact_mod_cast hu
    rw [← hm] at b
    linarith only [b]

theorem pool50 : (pool 2 230).card = 50 ∧ mass (pool 2 230) < 2 := by
  have h : ((candidates 2 230).length, tally (candidates 2 230)) =
      (50, 19078266889580195013601891820992757757219839668357012055907516904309700014933909014729740190, 37527519788898476695193360507423991967783840502510585362878348092116031948860199524739442233) := by decide +kernel
  obtain ⟨hk, hd, hm⟩ := pool_sound (by decide) h
  norm_num at hm
  exact ⟨hk, by linarith only [hm]⟩

theorem pool213 : (pool 2 1307).card = 213 ∧ mass (pool 2 1307) < 224/100 := by
  have h : ((candidates 2 1307).length, tally (candidates 2 1307)) =
      (213, 11161858850894038719556889195701685333424794638339968051591498808439960038826329922796050760611433470572584397122296889378549115874800351983437190259473396067677863322943542937282398988783508238390759689612703130677258268615738044560756958767949953020941389380317335519976483204665795427098899445099249099046170398584651763877889367715604803431474006481065495616136755246572134697398757104974146214556304682164605636049604402056819638984183151526317162456055248219001443393537152979493809086912489082711751411396438875436787241895319678096750873200402430, 24972324920929581995821863991575854896519631884715603461786983616565995748970673213220328773259651793784778811488877129247419689777923566357451149446789245136058828937196896607401260088824087143098871899348087360228979656182283065170645398265581171552512263934098747161670935189770681366128325872806982360725930004396842326498748931824289410885261297184594303630040392723637246582016137082151448141859238985482298552096873043499830147124340503383594852793178906308415669573991922530007052078352277554269178955303326692827527328197674490469357296261348771) := by decide +kernel
  obtain ⟨hk, hd, hm⟩ := pool_sound (by decide) h
  norm_num at hm
  exact ⟨hk, by linarith only [hm]⟩

theorem pool186 : (pool 7 1130).card = 186 ∧ mass (pool 7 1130) < 118446/100000 := by
  have h : ((candidates 7 1130).length, tally (candidates 7 1130)) =
      (186, 2516027461901613665779953166218051352274034500846862206123522475615236287524869890400734257066767571046742981653169298157214289554941925821731210896466855880511951982982630126992474520661697571524847947978360428665097265912447593671694169587404069819836810370129414187757616318236632010379512547975810576463712912154125251974503821632561018061710593295366817750800829980571679267000440920575264709760747305143068869068729991284316299352483566779124405062683157930816359166282071, 2980115212051646253303983834588819966967706559633273797796855532830351696015075912758428464203267441278559313574368192172794863322277160835389354218998155390581589998793066018322588185871446826715463415045509085904092202423046334415450844351697409621631434182043726968006366651212556636728012913936694740619673185227751079965923812295427348897565877372929585302842431090694012709757201372326912095405785958297973284753061403539087572675060717750051038023275448824725196430694756) := by decide +kernel
  obtain ⟨hk, hd, hm⟩ := pool_sound (by decide) h
  norm_num at hm
  exact ⟨hk, by linarith only [hm]⟩

theorem pool204 : (pool 7 1280).card = 204 ∧ mass (pool 7 1280) < 119938/100000 := by
  have h : ((candidates 7 1280).length, tally (candidates 7 1280)) =
      (204, 79258850094624205611708657373445483788729382234529068344764581339783317460222813260707990269857588663916917751590711860554809065138422871992681697092017061589657221315152100423657864993503479621547531323701451337489472085695077456047093500237223611198319166826835657847297185883210011101235853644267371243341364791119542030065812564062165986090712574731703958621933315664124745525558673229664485796885075452507140501913783125671174216643505923775419525200398480736383465547907856313283764103771433245840698069644829556404097630387923, 95056773046265195641437325498594075506022916383879727634634441200080960532839553855184283830961065828637179908829369182249917470084756831119968563068730448167819334287244271253212356002850501852816670014137957004090679490239811977033851572265260811738475888443463368137348401001003523068499898653881068608915601195233959989211365994785033175743342102488900461037671872224822162133508218891142364492214353161357659042863298649996122681708336424953519367953848093655908717401234246569733830029609489228254979094179309641711286820779822) := by decide +kernel
  obtain ⟨hk, hd, hm⟩ := pool_sound (by decide) h
  norm_num at hm
  exact ⟨hk, by linarith only [hm]⟩

theorem pool205 : M.card = 205 ∧ 10^535 ≤ D M ∧
    Upper (mass M) (10^130) (10^132) ∧ Upper (mass M) (10^395) (10^398) := by
  have h : ((candidates 7 1289).length, tally (candidates 7 1289)) =
      (205, 101689104671402855799822207410130555700939797406900794686332957858941996301465869413488351516227286255805405475290883317091820030572596544766610617369057890019530214947340144843553040786664964354445482688308962065998992685946784376108420960804357893167443491038830149018082289488158444242885600225595037305206971027006372424574437519691758960154384233380776178911940443997072048509291777753659535277403551805566661263955383750236116519953618100203863250832111250784779986297965779649943069345138748854413615623354316320866457259787705209, 122037098668452870213575797272069644358016131102752219623580752641043655681093370409462144145392905046805418740779671372687198923183881437198912348114273182060901863111849552118295110616650697356785335159462700287585831258063373843990478660716566845071662884039790336978065295670170730107986605826573678396482057698276290208188248383873259730464798630067990995469954945380110958762816603510565318129307900181474383692495525951070696574848439139139140768609987502641267267891331446205281787692092746113096978875901699099871985088690899549) := by decide +kernel
  obtain ⟨hk, hd, hm⟩ := pool_sound (by decide) h
  refine ⟨hk, ?_, ?_, ?_⟩
  · unfold M
    rw [hd]
    decide +kernel
  · exact verify_upper (c := 9544601220736779522117670758595168250400165194081755708957349548681761795583244781792456484812569191979778853558802150936869042705)
      (k := 4774249298468154489002842713596460258489621866864279420698453676619253104100731765871927763504739493133866614795599122551936134) hm (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact verify_upper (c := 16931419683861690254018178318287442414650655800015929299670556880010579903358881025712448160371903191909197684306260763948696558594286744560408098827514899892980599336821993064740188415583369301722660387655928690242126536006901908979492776425625747386022217858947562251295147264828232240991606339520422041080293893391244194434494202969466931611318193913255107193576085660330589134888834132589077)
      (k := 8469166671114905750022705202907964388767362105135565415074661824706413473456920263541888641520267049690502943316061035985125614001036709420671210755998426992099829169736978090255215572122545526379173314578155220987407801070373886636689479610449091871550578149870695223213655131894470162789874103302064396779391265024899149388604606770056615123844095768646392158526167890231812304792044725663) hm (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem more205 : Upper (mass M) (10^133) (10^136) ∧
    Upper (mass M) (10^402) (10^406) ∧ Upper (mass M) (10^295) (10^300) := by
  have h : ((candidates 7 1289).length, tally (candidates 7 1289)) =
      (205, 101689104671402855799822207410130555700939797406900794686332957858941996301465869413488351516227286255805405475290883317091820030572596544766610617369057890019530214947340144843553040786664964354445482688308962065998992685946784376108420960804357893167443491038830149018082289488158444242885600225595037305206971027006372424574437519691758960154384233380776178911940443997072048509291777753659535277403551805566661263955383750236116519953618100203863250832111250784779986297965779649943069345138748854413615623354316320866457259787705209, 122037098668452870213575797272069644358016131102752219623580752641043655681093370409462144145392905046805418740779671372687198923183881437198912348114273182060901863111849552118295110616650697356785335159462700287585831258063373843990478660716566845071662884039790336978065295670170730107986605826573678396482057698276290208188248383873259730464798630067990995469954945380110958762816603510565318129307900181474383692495525951070696574848439139139140768609987502641267267891331446205281787692092746113096978875901699099871985088690899549) := by decide +kernel
  obtain ⟨_, _, hm⟩ := pool_sound (by decide) h
  refine ⟨?_, ?_, ?_⟩
  · exact verify_upper (c := 2622669850836373555640524817581551495195717368264956935680492313844941888775858709240043824295578703033324477968440714160589996136203)
      (k := 1311870386817750840306358800986858126843596411336149546520589268799220258705852488216474620464654591498558844379752467697775674728) hm (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact verify_upper (c := 1667256214807837676150000666712113257921917833091370106895397456426614409329977858157561265393849403246206630111081354215481823584326809219244149999739583404968211128126619095257515562636334122549676196840187040855003458216225027828847105969893725619865871863727707714937619360866463191914870223897364511566014757305646813681885321514773615656735120279591074141188090162627280640034283745461960147888163)
      (k := 833968505317872127372963105042664040404002639799028388886112822911855200955569103314839384055320648431657538588313676044634803714318387514220861747851117719625903352145484742030646834018963223692764319533328907373911460334520503427869741949524760037350094529901908664238771608811442437152276612282076067169974157310273716232294703709327362247204904837438492697650077396591630041640847285468771259522) hm (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact verify_upper (c := 14477438072874270042778210585502040699797072468431516301735788546512509545176548405904557953648961776901302513491062166180308293895982658254200522464529975823789538588282834567806191213018344274271102514393423193609693426478215609542747865975482743080400875229928227173266803747455500242055378857)
      (k := 7241674844714006447055428938230940315371490699196717772593918000677674226635873972229333304239590109096227535606964562932054036801124710253996608391963817147202331893973349271784180489465546875679190813221460239432796793220488793162453858674223234382745218238968002326764109520058548358967770) hm (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem table1061 : (pool 7 1061).card = 174 ∧ mass (pool 7 1061) < 11734911/10000000 := by
  have h : ((candidates 7 1061).length, tally (candidates 7 1061)) =
      (174, 847176712669678034512592372408673602201141605748844945323976008149478597959449344219689009986896874679380596746717272342255730410321963996000520216420717946969442244375374729982716415056429030979465505571708264646353705419355864884844507415750900782321875974634205360794139103574534366726753375368234671676204836792849253097618283854550604627656201643563351588689694350711485297894390845855293016558915266035153101378277585179360366101527253, 994154282465640912484710147481001115368394170901004614796141183758126442620226654483152729208599297057416260654825020711763721229092336417742996261904562929265511057892689438251391979356137739671027947655485333976177294152023595749538798318244015330763283006266828377742609602734710400728705041577168274181629258811401637331056590153436081804948826949991059470401595311235153042312676804336195896209074764672761724438583645138765045636679350) := by decide +kernel
  obtain ⟨hk, _, hm⟩ := pool_sound (by decide) h
  norm_num at hm
  exact ⟨hk, by linarith only [hm]⟩

theorem table1151 : (pool 7 1151).card = 186 ∧ mass (pool 7 1151) < 11844526/10000000 := by
  have h : ((candidates 7 1151).length, tally (candidates 7 1151)) =
      (186, 2516027461901613665779953166218051352274034500846862206123522475615236287524869890400734257066767571046742981653169298157214289554941925821731210896466855880511951982982630126992474520661697571524847947978360428665097265912447593671694169587404069819836810370129414187757616318236632010379512547975810576463712912154125251974503821632561018061710593295366817750800829980571679267000440920575264709760747305143068869068729991284316299352483566779124405062683157930816359166282071, 2980115212051646253303983834588819966967706559633273797796855532830351696015075912758428464203267441278559313574368192172794863322277160835389354218998155390581589998793066018322588185871446826715463415045509085904092202423046334415450844351697409621631434182043726968006366651212556636728012913936694740619673185227751079965923812295427348897565877372929585302842431090694012709757201372326912095405785958297973284753061403539087572675060717750051038023275448824725196430694756) := by decide +kernel
  obtain ⟨hk, _, hm⟩ := pool_sound (by decide) h
  norm_num at hm
  exact ⟨hk, by linarith only [hm]⟩

theorem table1171 : (pool 7 1171).card = 189 ∧ mass (pool 7 1171) < 11870486/10000000 := by
  have h : ((candidates 7 1171).length, tally (candidates 7 1171)) =
      (189, 3883289090393856004411277616187312964169307273510285234349447690773301251313065543364644793221319230184577608623347082512383924826962926000955858867750272015449046653505165563897895221742074067922264752973792007736662638916332669945917622191290993903143617712708522477776654318652057666162603446232225912840168612746407686007312496267642594587448614593593163897360222390468795885328762188982161392222788606933539111779396938376002586072170375747770377991002034070592192478530456219374019, 4609652625906019578925394165077515390537097117492653580341125070144572982358669578735232380535413140218537472541405344374146765703332932695039804675680995192923973419784080271640002547360368907744164712205181341976075920678480322960475657783061229900838577867905029577463414166047316363793483195878272513944607554124405603248058129096359588693481449691584075726731203836122891075663011392125312919450527885915267026854090273978975196080619178657943490589319218377525780402778264014864989) := by decide +kernel
  obtain ⟨hk, _, hm⟩ := pool_sound (by decide) h
  norm_num at hm
  exact ⟨hk, by linarith only [hm]⟩

theorem table1201 : (pool 7 1201).card = 193 ∧ mass (pool 7 1201) < 11904300/10000000 := by
  have h : ((candidates 7 1201).length, tally (candidates 7 1201)) =
      (193, 7604973025948878637995237648318689813292296343700336582127621816374160517271623137299407108883396927110650344660091840337209537623667785915640546122895882994282278110193641623631731854628274184718706122664617298477669391448522184331460765963987352168523609390924282963447895740023865141435704284288019028256038545189528403582717541213565303625504499890226226608329851809550911851858591977216157187909068947767374313396175018877382598648978645690520064176529689809378529461842075141739231429522160279, 9053187499408425194942014798732690021098176058522506524155341473888754538356160138331210279413485776515588538381348369937963818215465787240155669202235071964992595401114700178076552200067291202395407477943684913823704269762420324103421021754329846362687742686211473288873255064923531211719683231764932345303580879233698203067239134038275745486840526861191319837993895901079294086257881137382394860099277380921275632551700642299417500548325288733463734661294282597040122649056154882345622200180261877) := by decide +kernel
  obtain ⟨hk, _, hm⟩ := pool_sound (by decide) h
  norm_num at hm
  exact ⟨hk, by linarith only [hm]⟩

theorem table1451 : (pool 1289 1451).card = 21 ∧ mass (pool 1289 1451) < 154218/10000000 := by
  have h : ((candidates 1289 1451).length, tally (candidates 1289 1451)) =
      (21, 665719306688070887390944700037290759419425613169103427820423376179, 10266548904662190934692582529578710740232873158958046446940227665) := by decide +kernel
  obtain ⟨hk, _, hm⟩ := pool_sound (by decide) h
  norm_num at hm
  exact ⟨hk, by linarith only [hm]⟩

theorem table1429 : (pool 1289 1429).card = 17 ∧ mass (pool 1289 1429) < 126381/10000000 := by
  have h : ((candidates 1289 1429).length, tally (candidates 1289 1429)) =
      (17, 156128938845680511725269235067942835573578279856088759, 1973173057424191308816256128411964422761963316142393) := by decide +kernel
  obtain ⟨hk, _, hm⟩ := pool_sound (by decide) h
  norm_num at hm
  exact ⟨hk, by linarith only [hm]⟩

theorem table1381 : (pool 1289 1381).card = 12 ∧ mass (pool 1289 1381) < 90860/10000000 := by
  have h : ((candidates 1289 1381).length, tally (candidates 1289 1381)) =
      (12, 28244386681064332336785594936365572049, 256627239630043992229566194715409232) := by decide +kernel
  obtain ⟨hk, _, hm⟩ := pool_sound (by decide) h
  norm_num at hm
  exact ⟨hk, by linarith only [hm]⟩

def L59 := pool 2 278
theorem facts59 : L59.card = 59 ∧ D L59 < 878 * 10^110 ∧ mass L59 < 2002351/1000000 := by
  have h : ((candidates 2 278).length, tally (candidates 2 278)) =
      (59, 87714969705038411076272137418539099801877190558970371113762453702525982911939243939521562715111692818014473106390, 175636082873341564684671289123778153759378069487679013096202191800133629105733628437059606061900332076198873516363) := by decide +kernel
  obtain ⟨hk, hd, hm⟩ := pool_sound (by decide) h
  norm_num at hm
  refine ⟨hk, ?_, ?_⟩
  · unfold L59
    rw [hd]
    decide +kernel
  · unfold L59
    linarith only [hm]


def R := pool 5 331

def Near (s : ℚ) : Prop :=
  ∃ c k : ℕ, c ≤ 10^68 ∧ 0 < (c : ℚ)*s - k ∧ (c : ℚ)*s - k ≤ 1/10^67

private theorem verify_near {d n c k : ℕ} {s : ℚ}
    (hm : (d : ℚ)*s = n) (hd : 0 < d) (hc : c ≤ 10^68)
    (hl : k*d < c*n) (hu : 10^67 * (c*n) ≤ 10^67 * (k*d) + d) : Near s := by
  have h : (0 : ℚ) < d := by exact_mod_cast hd
  refine ⟨c,k,hc,?_ ,?_⟩
  · apply pos_of_mul_pos_right _ h.le
    have h' : (k : ℚ)*d < (c : ℚ)*n := by exact_mod_cast hl
    rw [← hm] at h'
    linarith only [h']
  · apply (mul_le_mul_iff_right₀ h).mp
    have h' : (10 : ℚ)^67 * ((c : ℚ)*n) ≤ (10 : ℚ)^67 * ((k : ℚ)*d) + d :=
      by exact_mod_cast hu
    rw [← hm] at h'
    linarith only [h']

theorem pool57 : (pool 2 271).card = 57 ∧ mass (pool 2 271) < 2 := by
  have h : ((candidates 2 271).length, tally (candidates 2 271)) =
      (57, 1168489079156465704987173290774096471177444024124720198139827803196157871127649219224446996884272620699035170, 2331194144670278837283204579381538477535705838283915254740719173058496204621946749769200968569514576046142809) := by decide +kernel
  obtain ⟨hk, hd, hm⟩ := pool_sound (by decide) h
  norm_num at hm
  exact ⟨hk, by linarith only [hm]⟩

theorem pool66 : (pool 2 331).card = 66 ∧ mass (pool 2 331) < 20259/10000 := by
  have h : ((candidates 2 331).length, tally (candidates 2 331)) =
      (66, 19361386640700823163471425054312320082662897612571563761906962414215012369856637179096947335243680669607531475629148240284399976570, 39219927879059915233652765141454341378077296741232769927853642962429151026001571939770002488742846281087962593997451881000576239399) := by decide +kernel
  obtain ⟨hk, hd, hm⟩ := pool_sound (by decide) h
  norm_num at hm
  exact ⟨hk, by linarith only [hm]⟩

theorem pool55 : (pool 5 271).card = 55 ∧ mass (pool 5 271) < 116172/100000 := by
  have h : ((candidates 5 271).length, tally (candidates 5 271)) =
      (55, 194748179859410950831195548462349411862907337354120033023304633866026311854608203204074499480712103449839195, 226242207562204013854537806178298569703528191918885848270699333954727440891484288958138078527659009799491139) := by decide +kernel
  obtain ⟨hk, hd, hm⟩ := pool_sound (by decide) h
  norm_num at hm
  exact ⟨hk, by linarith only [hm]⟩

theorem pool63 : (pool 5 317).card = 63 ∧ mass (pool 5 317) < 118919/100000 := by
  have h : ((candidates 5 317).length, tally (candidates 5 317)) =
      (63, 10179488244322199349879823898166309191726023981373061914777582762468460762280040577863799860801093937753696885188826624755205035, 12105342840348736103046248853560327788665190634525882450810993053281719218303905037007727082128446806583507281630929926926942707) := by decide +kernel
  obtain ⟨hk, hd, hm⟩ := pool_sound (by decide) h
  norm_num at hm
  exact ⟨hk, by linarith only [hm]⟩

theorem pool64 : R.card = 64 ∧ 10^129 ≤ D R ∧ Near (mass R) := by
  have h : ((candidates 5 331).length, tally (candidates 5 331)) =
      (64, 3226897773450137193911904175718720013777149602095260626984493735702502061642772863182824555873946778267921912604858040047399996095, 3847573168634871544015540710476790218198591455126077798821862380652773452964617937309313284895518731624725505162193613460596043154) := by decide +kernel
  obtain ⟨hk, hd, hm⟩ := pool_sound (by decide) h
  refine ⟨hk, ?_, ?_⟩
  · unfold R
    rw [hd]
    decide +kernel
  · exact verify_near (c := 31047329345753235362161385154505470463121621666594504699563460889751) (k := 37019106192747226041488932265783999398624423988665229264257410282945) hm
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end E307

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

namespace E307
open Finset
set_option exponentiation.threshold 4096

theorem many_inside {Q : Bag} (hq : Primes Q) (hl : ∀ q ∈ Q, 7 ≤ q) (hc : Q.card ≤ 206)
    (hs : 119999/100000 ≤ mass Q) : 187 ≤ (Q ∩ M).card := by
  by_contra! h
  have H := cut (lo := 7) (hi := 1130) (by decide) (by decide)
    (hq.sub (show Q ∩ M ⊆ Q from inter_subset_left)) (fun p hp => hl p (mem_inter.mp hp).1)
  rw [pool186.1] at H
  have H' := tail (A := Q \ M) (b := 1289) (by decide) (by
    intro p hp
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hp
    exact le_of_not_gt (fun h' => hn (covers (hq p hm) (hl p hm) h')))
  have ha : ((Q ∩ M).card : ℚ) ≤ 186 := by exact_mod_cast (show (Q ∩ M).card ≤ 186 by omega)
  have hb : ((Q \ M).card : ℚ) + (Q ∩ M).card ≤ 206 := by
    exact_mod_cast (card_sdiff_add_card_inter Q M).trans_le hc
  push_cast at H H'
  linarith only [ha, hb, H, H', partsMass Q M, hs, pool186.2]

theorem one_outside {Q : Bag} (hq : Primes Q) (hl : ∀ q ∈ Q, 7 ≤ q) (hc : Q.card ≤ 206)
    (hs : 119999/100000 ≤ mass Q) {z : ℕ} (hz : z ∈ Q) (hmax : ∀ p ∈ Q, p ≤ z) :
    ∀ p ∈ Q.erase z, p ≤ 4000 := by
  let A := Q.filter (· ≤ 4000)
  have ha : A ⊆ Q := filter_subset _ _
  have hsize : 205 ≤ (Q ∩ A).card := by
    by_contra! h
    have H := cut (lo := 7) (hi := 1280) (by decide) (by decide)
      (hq.sub (show Q ∩ A ⊆ Q from inter_subset_left)) (fun p hp => hl p (mem_inter.mp hp).1)
    rw [pool204.1] at H
    have H' := tail (A := Q \ A) (b := 4000) (by decide) (by
      intro p hp
      obtain ⟨hm, hn⟩ := mem_sdiff.mp hp
      exact le_of_not_gt (fun h' => hn (mem_filter.mpr ⟨hm, h'.le⟩)))
    have h1 : ((Q ∩ A).card : ℚ) ≤ 204 := by exact_mod_cast (show (Q ∩ A).card ≤ 204 by omega)
    have h2 : ((Q \ A).card : ℚ) + (Q ∩ A).card ≤ 206 := by
      exact_mod_cast (card_sdiff_add_card_inter Q A).trans_le hc
    push_cast at H H'
    linarith only [h1, h2, H, H', partsMass Q A, hs, pool204.2]
  intro p hp
  obtain ⟨hne, hm⟩ := mem_erase.mp hp
  by_contra! hf
  have hz' := hf.trans_le (hmax p hm)
  have hpair : ({p,z} : Bag) ⊆ Q \ A := by
    intro r hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact mem_sdiff.mpr ⟨hm, fun ht => hf.not_ge (mem_filter.mp ht).2⟩
    · exact mem_sdiff.mpr ⟨hz, fun ht => hz'.not_ge (mem_filter.mp ht).2⟩
  have hh : 2 ≤ (Q \ A).card := by simpa [hne] using card_le_card hpair
  have := card_sdiff_add_card_inter Q A
  omega

theorem comparison {Q : Bag} (hq : Primes Q) (hl : ∀ q ∈ Q, 7 ≤ q) (hc : Q.card ≤ 206)
    (hs : 119999/100000 ≤ mass Q) {z : ℕ} (hz : z ∈ Q) (hmax : ∀ p ∈ Q, p ≤ z) :
    D (M \ Q.erase z) ≤ 10^60 ∧ D (M \ Q.erase z) * D (Q.erase z \ M) ≤ 10^128 := by
  let W := Q.erase z
  have hi := many_inside hq hl hc hs
  have he : Q ∩ M ⊆ insert z (W ∩ M) := by
    intro p hp
    by_cases h : p = z
    · simp [h]
    · obtain ⟨h1,h2⟩ := mem_inter.mp hp
      exact mem_insert_of_mem (mem_inter.mpr ⟨mem_erase.mpr ⟨h,h1⟩,h2⟩)
  have hw : 186 ≤ (W ∩ M).card := by
    have := (card_le_card he).trans (card_insert_le z (W ∩ M))
    omega
  have h1 : (M \ W).card ≤ 19 := by
    have h := card_sdiff_add_card_inter M W
    rw [inter_comm M W, pool205.1] at h
    omega
  have h2 : (W \ M).card ≤ 19 := by
    have h3 : W.card + 1 = Q.card := card_erase_add_one hz
    have := card_sdiff_add_card_inter W M
    omega
  have hh : D (M \ W) ≤ 1300^19 := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 1300) h1)
    apply prod_le_pow_card
    intro p hp
    have ht : p < 1289 := (fits (lo := 7) (hi := 1289) (mem_sdiff.mp hp).1).2
    omega
  have hx : D (W \ M) ≤ 4000^19 := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 4000) h2)
    apply prod_le_pow_card
    exact fun p hp => one_outside hq hl hc hs hz hmax p (mem_sdiff.mp hp).1
  exact ⟨hh.trans (by decide +kernel), (Nat.mul_le_mul hh hx).trans (by decide +kernel)⟩

theorem shapeQ {P Q : Bag} (hp : Primes P) (hq : Primes Q) (ht : P.card = 3)
    (e : mass P * mass Q = 1) (hc : (P ∪ Q).card ≤ 212) :
    Q.card % 2 = 0 ∧ (∀ q ∈ Q, 7 ≤ q) ∧ 119999/100000 ≤ mass Q ∧
      (6 - 5 * mass Q) * (D Q : ℚ) = 36 := by
  obtain ⟨g,hg,hp',hd,hn⟩ := shape hp hq ht e hc
  have hgp : Nat.Prime g := hp g (by rw [hp']; simp)
  have hpar : D Q % 2 = 1 := by have := hgp.eq_two_or_odd; omega
  have hqc := parity hpar
  rw [card_union_of_disjoint (separated hp hq e)] at hc
  have hlow : ∀ p ∈ Q, 7 ≤ p := by
    intro p h
    have hh := hq p h
    have ho := hh.eq_two_or_odd
    have h2 := hh.two_le
    have hne : p ∉ P := fun hh' => disjoint_left.mp (separated hp hq e) hh' h
    rw [hp'] at hne
    simp at hne
    have h5 : p ≠ 5 := by
      intro h5
      have hd' := dvdD h
      rw [h5,hd] at hd'
      omega
    omega
  have he : (6 - 5 * mass Q) * (D Q : ℚ) = 36 := by
    have his := ratio hq
    rw [hn] at his
    rw [hd] at his ⊢
    push_cast at his ⊢
    linarith only [his]
  refine ⟨by omega, hlow, ?_, he⟩
  have hbound : (5000000 : ℚ) ≤ D Q := by
    exact_mod_cast (show 5000000 ≤ D Q by omega)
  apply (mul_le_mul_iff_left₀ (posD' hq)).mp
  linarith only [he,hbound]

end E307

/-! A pair of one-sided rational approximations can control an unknown
    largest denominator. This module has no primality assumption on the
    reference set. -/
namespace E307
open Finset

def Clears (s w : ℚ) (t : ℕ) : Prop := ∃ j : ℤ, (t : ℚ) * (s - w) = (j : ℚ)

theorem Clears.extend {s w : ℚ} {t z : ℕ} (h : Clears s w t) (hz : 0 < z) :
    Clears s (w + 1 / (z : ℚ)) (t*z) := by
  obtain ⟨j, hj⟩ := h
  refine ⟨(z : ℤ)*j - t, ?_⟩
  have hz' : (0 : ℚ) < z := by exact_mod_cast hz
  push_cast
  rw [← hj]
  field_simp
  ring

private theorem ratio_pos {A : Bag} (h : ∀ a ∈ A, 0 < a) : (D A : ℚ) * mass A = N A := by
  unfold mass N
  rw [Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have h0 : (0 : ℚ) < a := by exact_mod_cast h a ha
  rw [mul_one_div, div_eq_iff h0.ne']
  exact_mod_cast (splitD ha).symm

theorem clear_sdiff {A B : Bag} (ha : ∀ a ∈ A, 0 < a) (hb : ∀ b ∈ B, 0 < b) :
    Clears (mass A) (mass B) (D (A \ B) * D (B \ A)) := by
  have h1 := partsMass A B
  have h2 := partsMass B A
  rw [inter_comm B A] at h2
  have h3 : mass A - mass B = mass (A \ B) - mass (B \ A) := by linarith
  have e1 := ratio_pos (A := A \ B) (fun p hp => ha p (mem_sdiff.mp hp).1)
  have e2 := ratio_pos (A := B \ A) (fun p hp => hb p (mem_sdiff.mp hp).1)
  refine ⟨(D (B \ A) : ℤ) * N (A \ B) - (D (A \ B) : ℤ) * N (B \ A), ?_⟩
  push_cast
  rw [h3, ← e1, ← e2]
  ring

theorem prod_balance (A B : Bag) :
    D A * (D (A \ B) * D (B \ A)) = D B * D (A \ B)^2 := by
  have h1 := partsD A B
  have h2 := partsD B A
  rw [inter_comm B A] at h2
  rw [← h1, ← h2]
  ring

/-- For an approximation just below 5s−6, clearing the difference s−w
    makes the positive quantity t(δ+c(6−5w)) an integer. -/
theorem barrier {s w : ℚ} {t scale cap : ℕ} (app : Upper s scale cap)
    (clr : Clears s w t) (ht : 0 < t) (hs : 2*t ≤ scale) (hw : 0 < 6 - 5*w) :
    1 ≤ 2 * (cap : ℚ) * t * (6 - 5*w) := by
  obtain ⟨c,k,hc,hl,hu⟩ := app
  obtain ⟨j,hj⟩ := clr
  let i : ℤ := 5*(c : ℤ)*j - (t : ℤ)*k
  let δ := (c : ℚ) * (5*s - 6) - k
  have ht' : (0 : ℚ) < t := by exact_mod_cast ht
  have hd : 0 < δ := hl
  have hi : (i : ℚ) = (t : ℚ) * (δ + c*(6 - 5*w)) := by
    unfold i δ
    push_cast
    rw [← hj]
    ring
  have hi0 : (0 : ℚ) < i := by
    rw [hi]
    exact mul_pos ht' (add_pos_of_pos_of_nonneg hd (mul_nonneg (by positivity) hw.le))
  have hi1 : (1 : ℚ) ≤ i := by
    have hh : 0 < i := by exact_mod_cast hi0
    exact_mod_cast (show 1 ≤ i by omega)
  have hs' : 2 * (t : ℚ) ≤ scale := by exact_mod_cast hs
  have hscale : (0 : ℚ) < scale := by linarith
  have hδ : 2 * (t : ℚ) * δ ≤ 1 := by
    have h := (le_div_iff₀ hscale).mp hu
    exact (show 2 * (t : ℚ) * δ ≤ δ * scale by
      rw [mul_comm δ]
      exact mul_le_mul_of_nonneg_right hs' hd.le).trans h
  have hc' : (c : ℚ) ≤ cap := by exact_mod_cast hc
  have hg := mul_le_mul_of_nonneg_right hc' (mul_pos ht' hw).le
  linarith only [hi,hi1,hδ,hg]

theorem first_step {s w : ℚ} {t scale cap z : ℕ} (app : Upper s scale cap)
    (clr : Clears s w t) (ht : 0 < t) (hs : 2*t ≤ scale) (hz : 0 < z)
    (hw : 0 < 6 - 5*w) (hlim : (6 - 5*w) * (z : ℚ) ≤ 41) :
    z ≤ 82 * cap * t := by
  have a := barrier app clr ht hs hw
  have hz' : (0 : ℚ) < z := by exact_mod_cast hz
  have h1 := mul_le_mul_of_nonneg_right a hz'.le
  have h2 := mul_le_mul_of_nonneg_left hlim (show 0 ≤ 2 * (cap : ℚ) * t by positivity)
  have hz'' : (z : ℚ) ≤ 82 * (cap : ℚ) * t := by linarith only [h1,h2]
  exact_mod_cast hz''

theorem last_step {s v : ℚ} {t scale cap z d : ℕ} (app : Upper s scale cap)
    (clr : Clears s v (t*z)) (ht : 0 < t) (hs : 2*(t*z) ≤ scale) (hz : 0 < z)
    (hv : 0 < 6 - 5*v) (he : (6 - 5*v) * ((d : ℚ) * z) = 36) :
    d ≤ 72 * cap * t := by
  have a := barrier app clr (Nat.mul_pos ht hz) hs hv
  rw [Nat.cast_mul] at a
  have h1 := mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α := ℚ) d)
  have h2 := congrArg (fun x : ℚ => 2 * (cap : ℚ) * t * x) he
  have hd' : (d : ℚ) ≤ 72 * (cap : ℚ) * t := by linarith only [h1,h2]
  exact_mod_cast hd'

end E307

/-! A lower bound for the three-prime branch of Erdős problem 307. -/

namespace E307
open Finset
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1000000

theorem double_barrier {Q : Bag} (hq : Primes Q)
    (he : (6 - 5 * mass Q) * (D Q : ℚ) = 36) {z : ℕ} (hz : z ∈ Q)
    {H T A B F C Z : ℕ}
    (hH : D (M \ Q.erase z) ≤ H) (hT : D (M \ Q.erase z) * D (Q.erase z \ M) ≤ T)
    (hc1 : Upper (mass M) A F) (hc2 : Upper (mass M) B C)
    (hA : 2*T ≤ A) (hZ0 : 82*F*T ≤ Z) (hB : 2*(T*Z) ≤ B) (hC : 72*C*H^2 < 10^535) :
    False := by
  let W := Q.erase z
  let t := D (M \ W) * D (W \ M)
  have hz0 := (hq z hz).pos
  have hz' : (0 : ℚ) < z := by exact_mod_cast hz0
  have hw : Primes W := hq.sub (erase_subset z Q)
  have hm : ∀ p ∈ M, 0 < p := by
    intro p hp
    have h : 7 ≤ p := (fits (lo := 7) (hi := 1289) hp).1
    omega
  have hclr : Clears (mass M) (mass W) t :=
    clear_sdiff hm (fun p hp => (hw p hp).pos)
  have ht : 0 < t := Nat.mul_pos
    (Finset.prod_pos (fun p hp => hm p (mem_sdiff.mp hp).1))
    (Finset.prod_pos (fun p hp => (hw p (mem_sdiff.mp hp).1).pos))
  change D (M \ W) ≤ H at hH
  change t ≤ T at hT
  have hM := pool205.2.1
  have hv : 0 < 6 - 5 * mass Q :=
    pos_of_mul_pos_left (by rw [he]; norm_num) (posD' hq).le
  have ed : (6 - 5 * mass Q) * ((D W : ℚ) * z) = 36 := by
    rw [← Nat.cast_mul, splitD hz, he]
  have eb : (6 - 5 * mass Q) * (z : ℚ) ≤ 36 := by
    have hd : (1 : ℚ) ≤ D W := by exact_mod_cast (show 1 ≤ D W from posD hw)
    have h := mul_le_mul_of_nonneg_left hd (mul_pos hv hz').le
    linarith only [h, ed]
  have em : mass W + 1 / (z : ℚ) = mass Q := splitMass hz
  have ev : 0 < 6 - 5 * mass W := by
    linarith only [em, hv, one_div_pos.mpr hz']
  have el : (6 - 5 * mass W) * (z : ℚ) ≤ 41 := by
    have hu := congrArg (fun x : ℚ => x * (z : ℚ)) em
    have hu' : (mass W + 1 / (z : ℚ)) * z = mass Q * z := hu
    rw [add_mul, one_div, inv_mul_cancel₀ hz'.ne'] at hu'
    linarith only [hu', eb]
  have hsmall : 2*t ≤ A :=
    (Nat.mul_le_mul_left 2 hT).trans hA
  have hZ : z ≤ Z := by
    have hr := first_step hc1 hclr ht hsmall hz0 ev el
    exact hr.trans ((Nat.mul_le_mul_left _ hT).trans hZ0)
  have hclr' : Clears (mass M) (mass Q) (t*z) := by
    rw [← em]
    exact hclr.extend hz0
  have htZ : 2*(t*z) ≤ B :=
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hT hZ)).trans hB
  have hD := last_step hc2 hclr' ht htZ hz0 hv ed
  have hbal : D M * t = D W * D (M \ W)^2 := prod_balance M W
  have hfin : D M ≤ 72 * C * (H)^2 := by
    apply Nat.le_of_mul_le_mul_right _ ht
    rw [hbal]
    calc
      _ ≤ (72 * C * t) * (H)^2 := Nat.mul_le_mul hD (Nat.pow_le_pow_left hH 2)
      _ = _ := by ring
  exact (not_le_of_gt hC) (hM.trans hfin)

theorem no_short_Q {Q : Bag} (hq : Primes Q) (hl : ∀ q ∈ Q, 7 ≤ q) (hc : Q.card ≤ 206)
    (hs : 119999/100000 ≤ mass Q) (he : (6 - 5 * mass Q) * (D Q : ℚ) = 36) :
    False := by
  have hne : Q.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at hs
    norm_num [mass] at hs
  obtain ⟨z,hz,hmax⟩ := exists_max_image Q (fun p => p) hne
  obtain ⟨hH,hT⟩ := comparison hq hl hc hs hz hmax
  obtain ⟨_,_,hc1,hc2⟩ := pool205
  exact double_barrier hq he hz (Z := 10^262) hH hT hc1 hc2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- No restriction on the size of any prime or on how the sets overlap. -/
theorem three_force_211 (P Q : Finset ℕ) (hp : Primes P) (hq : Primes Q)
    (h3 : P.card = 3) (e : mass P * mass Q = 1) : 211 ≤ (P ∪ Q).card := by
  by_contra! h
  obtain ⟨hc,hl,hs,he⟩ := shapeQ hp hq h3 e (by omega)
  rw [card_union_of_disjoint (separated hp hq e)] at h
  exact no_short_Q hq hl (by omega) hs he

/-- Symmetric statement with the original sums written out. -/
theorem three_symmetric (P Q : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (h3 : P.card = 3 ∨ Q.card = 3)
    (e : (∑ p ∈ P, 1 / (p : ℚ)) * (∑ q ∈ Q, 1 / (q : ℚ)) = 1) :
    211 ≤ (P ∪ Q).card := by
  rcases h3 with h | h
  · exact three_force_211 P Q hp hq h e
  · rw [union_comm]
    exact three_force_211 Q P hq hp h (by rw [mul_comm]; exact e)

end E307
#print axioms E307.three_symmetric

/-! Structural reduction for the four-prime branch. -/
namespace E307
open Finset
set_option maxHeartbeats 1200000

theorem splitN {P : Bag} (hp : Primes P) {g : ℕ} (hg : g ∈ P) :
    N P = g * N (P.erase g) + D (P.erase g) := by
  have hp' := hp.sub (erase_subset g P)
  have hg' : (0 : ℚ) < g := by exact_mod_cast (hp g hg).pos
  have h : (N P : ℚ) = (g : ℚ) * N (P.erase g) + D (P.erase g) := by
    rw [← ratio hp, ← ratio hp', ← splitMass hg, ← splitD hg, Nat.cast_mul]
    rw [mul_add, mul_assoc _ (g : ℚ) (1 / (g : ℚ)), mul_one_div, div_self hg'.ne', mul_one]
    ring
  exact_mod_cast h

theorem many58 {A : Bag} (ha : Primes A) (hm : 2 ≤ mass A) : 58 ≤ A.card := by
  have h := cut (lo := 2) (hi := 271) (by decide) (by decide) ha (fun p hp => (ha p hp).two_le)
  rw [pool57.1] at h
  push_cast at h
  by_contra! hh
  have hh' : (A.card : ℚ) ≤ 57 := by exact_mod_cast (show A.card ≤ 57 by omega)
  linarith only [h, hh', hm, pool57.2]

theorem small66 {A : Bag} (ha : Primes A) (hc : A.card ≤ 66) : mass A < 20259/10000 := by
  have h := cut (lo := 2) (hi := 331) (by decide) (by decide) ha (fun p hp => (ha p hp).two_le)
  rw [pool66.1] at h
  push_cast at h
  have hh' : (A.card : ℚ) ≤ 66 := by exact_mod_cast hc
  linarith only [h, hh', pool66.2]

theorem max_four {P Q : Bag} (hp : Primes P) (hq : Primes Q) (ht : P.card = 4)
    (e : mass P * mass Q = 1) (hc : (P ∪ Q).card ≤ 67) :
    ∃ g ∈ P, 100000 ≤ g ∧ 85/100 < mass P := by
  have hd := separated hp hq e
  have hu : Primes (P ∪ Q) := fun p h => (mem_union.mp h).elim (hp p) (hq p)
  have hs : mass (P ∪ Q) = mass P + mass Q := sum_union hd
  have he : 2 ≤ mass (P ∪ Q) := by
    rw [hs]
    by_contra! hh
    have h1 := mass_nonneg P
    have h2 := mass_nonneg Q
    have ht' : 0 < (2 - (mass P + mass Q)) * (2 + (mass P + mass Q)) :=
      mul_pos (by linarith) (by linarith)
    linarith only [sq_nonneg (mass P - mass Q), ht', e]
  have hqsize := many58 hu he
  rw [card_union_of_disjoint hd] at hqsize
  obtain ⟨g,hg,hm⟩ := exists_max_image P (fun x => x) (card_pos.mp (by omega))
  have hl : 2^54 ≤ D Q :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 54 ≤ Q.card by omega)).trans
      (Q.pow_card_le_prod (fun p => p) 2 (fun p h => (hq p h).two_le))
  have hbig : 100000 ≤ g := by
    by_contra! hh
    rw [exchange hp hq e] at hl
    have hu' : N P ≤ ∑ _ ∈ P, (100000 : ℕ)^3 := by
      apply Finset.sum_le_sum
      intro p h
      have hpc : (P.erase p).card = 3 := by rw [card_erase_of_mem h, ht]
      rw [← hpc]
      apply Finset.prod_le_pow_card
      intro r hr
      exact le_trans (hm r (mem_erase.mp hr).2) hh.le
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, ht] at hu'
    omega
  have hgin : g ∈ P ∪ Q := mem_union_left _ hg
  have hcut := small66 (hu.sub (erase_subset g (P ∪ Q)))
    (by rw [card_erase_of_mem hgin]; omega)
  have h1 := splitMass hgin
  rw [hs] at h1
  have hg' : 1 / (g : ℚ) ≤ 1/100000 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast hbig)
  refine ⟨g,hg,hbig,?_⟩
  apply reciprocal_gap (r := 2026/1000) e (mass_nonneg P) _ (by norm_num) (by norm_num)
  linarith only [hg',hcut,h1]

theorem triple_shape {A : Bag} (ha : Primes A) (ht : A.card = 3) (hm : 849/1000 < mass A) :
    ∃ r : ℕ, 5 ≤ r ∧ r ≤ 100 ∧ A = {2,3,r} := by
  obtain ⟨a,b,r,hab,hbr,rfl⟩ := order_three ht
  have pa := ha a (by simp)
  have pb := ha b (by simp)
  have pr := ha r (by simp)
  rw [triple_mass hab hbr] at hm
  have h2 : a = 2 := by
    by_contra hh
    have ha2 := pa.two_le
    have h1 : 1/(a : ℚ) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (show 3 ≤ a by omega))
    have h2 : 1/(b : ℚ) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (show 4 ≤ b by omega))
    have h3 : 1/(r : ℚ) ≤ 1/5 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (show 5 ≤ r by omega))
    linarith only [hm,h1,h2,h3]
  subst a
  have ho1 := pb.eq_two_or_odd
  have ho2 := pr.eq_two_or_odd
  have h3 : b = 3 := by
    by_contra hh
    have h2 : 1/(b : ℚ) ≤ 1/5 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (show 5 ≤ b by omega))
    have h3 : 1/(r : ℚ) ≤ 1/7 := one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (show 7 ≤ r by omega))
    push_cast at hm
    linarith only [hm,h2,h3]
  subst b
  refine ⟨r,by omega,?_,rfl⟩
  by_contra! hh
  have h1 : 1/(r : ℚ) ≤ 1/100 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast hh.le)
  push_cast at hm
  linarith only [hm,h1]

/-- For an auxiliary prime f dividing 5r+6, adjoining r and f to Q
    forces a nearly maximal sum. The square is centered at 1/2 of
    (1.18923 + 2/3). The argument is uniform in r. -/
theorem auxiliary_mass {r f : ℕ} (hr : 5 ≤ r) (hf : 0 < f) (hd : f ≤ 5*r+6)
    {t y : ℚ} (ht : 0 ≤ t) (ht' : t ≤ 1/100000) (hy : 0 ≤ y)
    (e : (5/6 + 1/(r : ℚ) + t) * y = 1) :
    118923/100000 ≤ 1/(r : ℚ) + 1/(f : ℚ) + y := by
  let s : ℚ := 5/6 + 1/(r : ℚ)
  have hr' : (0 : ℚ) < r := by exact_mod_cast (show 0 < r by omega)
  have hf' : (0 : ℚ) < f := by exact_mod_cast hf
  have hs : 5/6 ≤ s := le_add_of_nonneg_right (by positivity)
  have hs' : 0 < s := by linarith
  have h1 : 1/(5*(r : ℚ)+6) ≤ 1/(f : ℚ) :=
    one_div_le_one_div_of_le hf' (by exact_mod_cast hd)
  have h2 : s*(1/(5*(r : ℚ)+6)) = (s-5/6)/6 := by
    unfold s
    field_simp
    ring
  change (s + t)*y = 1 at e
  have hy' : y ≤ 6/5 := by
    have := mul_le_mul_of_nonneg_right (show 5/6 ≤ s+t by linarith) hy
    linarith only [this,e]
  have hh := mul_le_mul ht' hy' hy (by norm_num)
  have h' := mul_le_mul_of_nonneg_left h1 hs'.le
  have h3 : 1/(r : ℚ) = s - 5/6 := by unfold s; ring
  rw [h3]
  apply (mul_le_mul_iff_right₀ hs').mp
  linarith only [sq_nonneg (s-(118923/100000+2/3)/2), hh, h', h2, e]

end E307

namespace E307
open Finset
set_option maxHeartbeats 1200000

theorem missing {A : Bag} (ha : Primes A) {f : ℕ} (hf : Nat.Prime f) (hd : f ∣ N A) :
    ¬ f ∣ D A := by
  intro hh
  have he : Nat.gcd (D A) (N A) = 1 := reduced ha
  have h := Nat.dvd_gcd hh hd
  rw [he] at h
  exact hf.ne_one (Nat.dvd_one.mp h)

theorem four_data {P Q : Bag} (hp : Primes P) (hq : Primes Q) (ht : P.card = 4)
    (e : mass P * mass Q = 1) (hc : (P ∪ Q).card ≤ 67) :
    Q.card ≤ 62 ∧ (∃ r f : ℕ, Primes (insert r (insert f Q)) ∧
      (∀ p ∈ insert r (insert f Q), 5 ≤ p) ∧
      118923/100000 ≤ mass (insert r (insert f Q))) ∧
    (∃ a d : ℕ, 0 < a ∧ a ≤ 600 ∧ 0 < d ∧ d ≤ 600 ∧
      ((d : ℚ) - (a : ℚ) * mass Q) * (D Q : ℚ) = (d : ℚ)^2) := by
  obtain ⟨g,hg,hbig,hm⟩ := max_four hp hq ht e hc
  let A := P.erase g
  have ha : Primes A := hp.sub (erase_subset g P)
  have h3 : A.card = 3 := by unfold A; rw [card_erase_of_mem hg, ht]
  have he : mass A + 1/(g : ℚ) = mass P := splitMass hg
  have ht' : 1/(g : ℚ) ≤ 1/100000 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hbig)
  obtain ⟨r,hr,hr',hA⟩ := triple_shape ha h3 (by linarith only [ht',he,hm])
  have hd : D A = 6*r := by
    rw [hA]
    simp [D, show 2 ≠ r by omega, show 3 ≠ r by omega]
    ring
  have hn : N A = 5*r + 6 := by
    rw [hA, triple_num (by decide : 2 < 3) (show 3 < r by omega)]
  have hD : D Q = g * N A + D A := by rw [exchange hp hq e, splitN hp hg]
  have hN : N Q = D A * g := by
    rw [← exchange hq hp (by rw [mul_comm, e])]
    exact (splitD hg).symm
  have hsub : A ⊆ P := erase_subset g P
  have h2 : 2 ∈ A := by rw [hA]; simp
  have h3' : 3 ∈ A := by rw [hA]; simp
  have hrm : r ∈ A := by rw [hA]; simp
  have hno : ∀ p ∈ A, p ∉ Q := fun p hh =>
    disjoint_left.mp (separated hp hq e) (hsub hh)
  have hodd : D Q % 2 = 1 := by
    have hh : ¬ 2 ∣ D Q := by
      rw [exchange hp hq e]
      intro hdv
      exact missing hp Nat.prime_two hdv (dvdD (hsub h2))
    omega
  have heven := parity hodd
  have htw : 2 ∣ N Q := by rw [hN]; exact dvd_mul_of_dvd_left (dvdD h2) g
  have hev := Nat.mod_eq_zero_of_dvd htw
  rw [card_union_of_disjoint (separated hp hq e)] at hc
  have hqc : Q.card ≤ 62 := by omega
  refine ⟨hqc, ?_, ?_⟩
  · obtain ⟨f,hf,hf'⟩ := Nat.exists_prime_and_dvd (show N A ≠ 1 by omega)
    have hna := missing ha hf hf'
    have hnf : f ∉ Q := by
      intro h
      have hh := dvdD h
      rw [hD] at hh
      exact hna ((Nat.dvd_add_right (dvd_mul_of_dvd_right hf' g)).mp hh)
    have hnA : f ∉ A := fun h => hna (dvdD h)
    have hfr : r ≠ f := fun h => hnA (h ▸ hrm)
    have h5 : ∀ p : ℕ, Nat.Prime p → p ≠ 2 → p ≠ 3 → 5 ≤ p := by
      intro p pp h2' h3''
      have hu := pp.two_le
      have ho := pp.eq_two_or_odd
      omega
    have hf5 : 5 ≤ f := h5 f hf (fun h => hnA (h.symm ▸ h2)) (fun h => hnA (h.symm ▸ h3'))
    have hq5 : ∀ p ∈ Q, 5 ≤ p := by
      intro p h
      exact h5 p (hq p h) (fun he' => hno 2 h2 (he' ▸ h)) (fun he' => hno 3 h3' (he' ▸ h))
    refine ⟨r, f, ?_, ?_, ?_⟩
    · intro p h
      simp only [mem_insert] at h
      rcases h with rfl | rfl | h
      · exact ha _ hrm
      · exact hf
      · exact hq p h
    · intro p h
      simp only [mem_insert] at h
      rcases h with rfl | rfl | h
      · exact hr
      · exact hf5
      · exact hq5 p h
    · have hfmax : f ≤ 5*r+6 := by
        rw [← hn]
        exact Nat.le_of_dvd (by omega) hf'
      have hh : (5/6 + 1/(r : ℚ) + 1/(g : ℚ)) * mass Q = 1 := by
        rw [hA, triple_mass (by decide : 2 < 3) (show 3 < r by omega)] at he
        norm_num at he
        rw [← he] at e
        convert e using 1
        ring
      have hgoal := auxiliary_mass hr hf.pos hfmax (by positivity) ht' (mass_nonneg Q) hh
      have hnr : r ∉ insert f Q := by simp [hfr,hno r hrm]
      unfold mass
      rw [sum_insert hnr, sum_insert hnf, ← add_assoc]
      exact hgoal
  · refine ⟨N A, D A, by omega, by omega, by omega, by omega, ?_⟩
    have h1 := ratio hq
    rw [hN, Nat.cast_mul] at h1
    have h2' : (D Q : ℚ) = (g : ℚ) * N A + D A := by exact_mod_cast hD
    have h3'' := congrArg (fun x : ℚ => (D A : ℚ)*x) h2'
    have h4 := congrArg (fun x : ℚ => (N A : ℚ)*x) h1
    linarith only [h3'',h4]

end E307

namespace E307
open Finset
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096

theorem compare64 {U : Bag} (hu : Primes U) (hl : ∀ p ∈ U, 5 ≤ p) (hc : U.card ≤ 64)
    (hm : 118923/100000 ≤ mass U) :
    56 ≤ (U ∩ R).card ∧ ∀ p ∈ U, p ≤ 40000 := by
  constructor
  · by_contra! hh
    have H := cut (lo := 5) (hi := 271) (by decide) (by decide)
      (hu.sub (show U ∩ R ⊆ U from inter_subset_left)) (fun p hp => hl p (mem_inter.mp hp).1)
    rw [pool55.1] at H
    have H' := tail (A := U \ R) (b := 331) (by decide) (by
      intro p hp
      obtain ⟨hp', hn⟩ := mem_sdiff.mp hp
      exact le_of_not_gt (fun h' => hn (covers (hu p hp') (hl p hp') h')))
    have ha : ((U ∩ R).card : ℚ) ≤ 55 := by exact_mod_cast (show (U ∩ R).card ≤ 55 by omega)
    have hb : ((U \ R).card : ℚ) + (U ∩ R).card ≤ 64 := by
      exact_mod_cast (card_sdiff_add_card_inter U R).trans_le hc
    push_cast at H H'
    linarith only [ha,hb,H,H',partsMass U R,hm,pool55.2]
  · intro p hp
    by_contra! hh
    have hcut := cut (lo := 5) (hi := 317) (by decide) (by decide)
      (hu.sub (erase_subset p U)) (fun r hr => hl r (mem_erase.mp hr).2)
    rw [pool63.1] at hcut
    have hpc : ((U.erase p).card : ℚ) ≤ 63 := by
      exact_mod_cast (show (U.erase p).card ≤ 63 by rw [card_erase_of_mem hp]; omega)
    have hb : 1 / (p : ℚ) ≤ 1/40000 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hh.le)
    push_cast at hcut
    linarith only [hm, splitMass hp, hpc, hb, hcut, pool63.2]

theorem four_bounds {Q : Bag} (hc : Q.card ≤ 62) {r f : ℕ}
    (hu : Primes (insert r (insert f Q))) (hl : ∀ p ∈ insert r (insert f Q), 5 ≤ p)
    (hm : 118923/100000 ≤ mass (insert r (insert f Q))) :
    D (R \ Q) ≤ 10^26 ∧ D (R \ Q) * D (Q \ R) ≤ 10^63 := by
  let U := insert r (insert f Q)
  have huc : U.card ≤ 64 := by
    have ha := card_insert_le r (insert f Q)
    have hb := card_insert_le f Q
    unfold U
    omega
  obtain ⟨hi, hmax⟩ := compare64 hu hl huc hm
  have his : U ∩ R ⊆ insert r (insert f (Q ∩ R)) := by
    intro p hp
    obtain ⟨hh, hr⟩ := mem_inter.mp hp
    simp only [U, mem_insert] at hh
    simp only [mem_insert, mem_inter]
    tauto
  have hqc : 54 ≤ (Q ∩ R).card := by
    have h := (card_le_card his).trans (card_insert_le r (insert f (Q ∩ R)))
    have h' := card_insert_le f (Q ∩ R)
    change 56 ≤ (U ∩ R).card at hi
    omega
  have h1 : (R \ Q).card ≤ 10 := by
    have h := card_sdiff_add_card_inter R Q
    rw [inter_comm R Q, pool64.1] at h
    omega
  have h2 : (Q \ R).card ≤ 8 := by
    have h := card_sdiff_add_card_inter Q R
    omega
  have hh : D (R \ Q) ≤ 331^10 := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 331) h1)
    apply Finset.prod_le_pow_card
    intro p hp
    exact (fits (lo := 5) (hi := 331) (mem_sdiff.mp hp).1).2.le
  have hx : D (Q \ R) ≤ 40000^8 := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 40000) h2)
    apply Finset.prod_le_pow_card
    intro p hp
    exact hmax p (mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mp hp).1))
  exact ⟨hh.trans (by decide +kernel), (Nat.mul_le_mul hh hx).trans (by decide +kernel)⟩

end E307

namespace E307
open Finset
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 4096

/-- A single approximation to the common reference sum suffices for
    every small positive slope a and integer d in this range. -/
theorem uniform_gap {s w : ℚ} {a d t : ℕ} (app : Near s) (clr : Clears s w t)
    (ha : 0 < a) (ha' : a ≤ 600) (ht : 0 < t) (ht' : t ≤ 10^63)
    (hw : 0 < (d : ℚ) - (a : ℚ)*w) :
    1 ≤ 2 * (10 : ℚ)^68 * t * ((d : ℚ) - (a : ℚ)*w) := by
  obtain ⟨c,k,hc,hl,hu⟩ := app
  obtain ⟨j,hj⟩ := clr
  let i : ℤ := (a : ℤ)*c*j + (t : ℤ)*((c : ℤ)*d - (a : ℤ)*k)
  let δ := (c : ℚ)*s - k
  have ht0 : (0 : ℚ) < t := by exact_mod_cast ht
  have ha0 : (0 : ℚ) < a := by exact_mod_cast ha
  have hd : 0 < δ := hl
  have hi : (i : ℚ) = (t : ℚ) * (a*δ + c*((d : ℚ) - (a : ℚ)*w)) := by
    unfold i δ
    push_cast
    rw [← hj]
    ring
  have hi0 : (0 : ℚ) < i := by
    rw [hi]
    exact mul_pos ht0 (add_pos_of_pos_of_nonneg (mul_pos ha0 hd) (mul_nonneg (by positivity) hw.le))
  have hi1 : (1 : ℚ) ≤ i := by
    have hh : 0 < i := by exact_mod_cast hi0
    exact_mod_cast (show 1 ≤ i by omega)
  have hsmall : 2 * (t : ℚ) * a ≤ 10^67 := by
    have hnat : 2*t*a ≤ 10^67 :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 ht') ha').trans (by decide +kernel)
    exact_mod_cast hnat
  have hδ : 2 * (t : ℚ) * a * δ ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hsmall hd.le
    have h2 := (le_div_iff₀ (by norm_num : (0 : ℚ) < 10^67)).mp hu
    exact h1.trans ((mul_comm _ _).trans_le h2)
  have hc' : (c : ℚ) ≤ 10^68 := by exact_mod_cast hc
  have hg := mul_le_mul_of_nonneg_right hc' (mul_pos ht0 hw).le
  linarith only [hi,hi1,hδ,hg]

theorem four_force_68 (P Q : Finset ℕ) (hp : Primes P) (hq : Primes Q)
    (ht : P.card = 4) (e : mass P * mass Q = 1) : 68 ≤ (P ∪ Q).card := by
  by_contra! h
  obtain ⟨hc,⟨r,f,hu,hl,hm⟩,⟨a,d,ha,ha',hd,hd',he⟩⟩ := four_data hp hq ht e (by omega)
  obtain ⟨hH,hT⟩ := four_bounds hc hu hl hm
  let t := D (R \ Q) * D (Q \ R)
  have hr : ∀ p ∈ R, 0 < p := by
    intro p hp'
    have h5 := (fits (lo := 5) (hi := 331) hp').1
    omega
  have hclr : Clears (mass R) (mass Q) t := clear_sdiff hr (fun p h' => (hq p h').pos)
  have ht0 : 0 < t := Nat.mul_pos
    (Finset.prod_pos (fun p hh => hr p (mem_sdiff.mp hh).1))
    (Finset.prod_pos (fun p hh => (hq p (mem_sdiff.mp hh).1).pos))
  have hd0 : (0 : ℚ) < d := by exact_mod_cast hd
  have hw : 0 < (d : ℚ) - (a : ℚ) * mass Q :=
    pos_of_mul_pos_left (by rw [he]; positivity) (posD' hq).le
  have hgap := uniform_gap pool64.2.2 hclr ha ha' ht0 hT hw
  have hbound : D Q ≤ 2 * 10^68 * t * 600^2 := by
    have h1 := mul_le_mul_of_nonneg_right hgap (posD' hq).le
    rw [one_mul, mul_assoc (2 * (10 : ℚ)^68 * t), he] at h1
    have h2 : D Q ≤ 2 * 10^68 * t * d^2 := by exact_mod_cast h1
    exact h2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd' 2))
  have hfin : D R ≤ 2 * 10^68 * 600^2 * (10^26)^2 := by
    apply Nat.le_of_mul_le_mul_right _ ht0
    have hbal : D R * t = D Q * D (R \ Q)^2 := prod_balance R Q
    rw [hbal]
    calc
      _ ≤ (2 * 10^68 * t * 600^2) * (10^26)^2 := Nat.mul_le_mul hbound (Nat.pow_le_pow_left hH 2)
      _ = _ := by ring
  exact (by decide +kernel : ¬ (10^129 : ℕ) ≤ 2 * 10^68 * 600^2 * (10^26)^2)
    (pool64.2.1.trans hfin)

theorem four_symmetric (P Q : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (h4 : P.card = 4 ∨ Q.card = 4)
    (e : (∑ p ∈ P, 1 / (p : ℚ)) * (∑ q ∈ Q, 1 / (q : ℚ)) = 1) :
    68 ≤ (P ∪ Q).card := by
  rcases h4 with h | h
  · exact four_force_68 P Q hp hq h e
  · rw [union_comm]
    exact four_force_68 Q P hq hp h (by rw [mul_comm]; exact e)

end E307
#print axioms E307.four_symmetric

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

/-! A fixed support and one arbitrary fresh prime. -/
namespace E307
open Finset
set_option maxHeartbeats 1800000

def fixedList (f : ℕ) := f :: 283 :: ((List.range 272).filter fun p => decide (Nat.Prime p))
def fixedCore (f : ℕ) : Bag := (fixedList f).toFinset

theorem mem_fixed {f x : ℕ} :
    x ∈ fixedCore f ↔ x = f ∨ x = 283 ∨ (x ≤ 271 ∧ Nat.Prime x) := by
  simp [fixedCore, fixedList, Nat.lt_succ_iff]

theorem fixedValues {f d n : ℕ} (hp : Primes (fixedCore f)) (hn : (fixedList f).Nodup)
    (ht : tally (fixedList f) = (d,n)) : D (fixedCore f) = d ∧ N (fixedCore f) = n := by
  have hs := tally_sound _ hn (fun i hi => (hp i (List.mem_toFinset.mpr hi)).pos)
  rw [ht] at hs
  change D (fixedCore f) = d ∧ (d : ℚ) * mass (fixedCore f) = n at hs
  refine ⟨hs.1,?_⟩
  have h := ratio hp
  rw [hs.1,hs.2] at h
  exact_mod_cast h.symm

theorem monotoneN {A B : Bag} (hp : Primes B) (h : A ⊆ B) : N A ≤ N B := by
  have hd : D A ≤ D B :=
    Nat.le_of_dvd (posD hp) (prod_dvd_prod_of_subset A B (fun i => i) h)
  have hm : mass A ≤ mass B := by
    apply Finset.sum_le_sum_of_subset_of_nonneg h
    intros
    positivity
  have hn : (N A : ℚ) ≤ N B := by
    rw [← ratio (hp.sub h), ← ratio hp]
    exact mul_le_mul (by exact_mod_cast hd) hm (mass_nonneg A) (posD' hp).le
  exact_mod_cast hn

theorem unionN {P Q : Bag} (hp : Primes P) (hq : Primes Q) (e : mass P * mass Q = 1) :
    N (P ∪ Q) = D P ^ 2 + D Q ^ 2 := by
  have hu : Primes (P ∪ Q) := fun p h => (mem_union.mp h).elim (hp p) (hq p)
  have hd := separated hp hq e
  have hD : D (P ∪ Q) = D P * D Q := prod_union hd
  have hS : mass (P ∪ Q) = mass P + mass Q := sum_union hd
  have h : (N (P ∪ Q) : ℚ) = (D P : ℚ)^2 + (D Q : ℚ)^2 := by
    rw [← ratio hu, hD, hS, Nat.cast_mul]
    calc
      _ = (D Q : ℚ)*((D P : ℚ)*mass P) + (D P : ℚ)*((D Q : ℚ)*mass Q) := by ring
      _ = _ := by
        rw [ratio hp, ratio hq, ← exchange hp hq e, ← exchange hq hp (by rw [mul_comm,e])]
        ring
  exact_mod_cast h

theorem last_le {C P Q : Bag} {z : ℕ} (hp : Primes P) (hq : Primes Q)
    (e : mass P * mass Q = 1) (hc : Primes C) (hu : P ∪ Q = insert z C) (hz : z ∈ P) :
    z ≤ N C := by
  have hs : Q ⊆ C := by
    intro p h
    have ht : p ∈ P ∪ Q := mem_union_right _ h
    rw [hu,mem_insert] at ht
    exact ht.resolve_left (fun he => disjoint_left.mp (separated hp hq e) (he.symm ▸ hz) h)
  have hh := Nat.le_of_dvd (posD hp) (dvdD hz)
  rw [exchange hq hp (by rw [mul_comm,e])] at hh
  exact hh.trans (monotoneN hc hs)

theorem tail_equations {C P Q : Bag} {z : ℕ} (hp : Primes P) (hq : Primes Q)
    (e : mass P * mass Q = 1) (hz : z ∉ C) (hu : P ∪ Q = insert z C) :
    Primes C ∧ Nat.Prime z ∧ z ≤ N C ∧
    (D P + D Q)^2 = (N C + 2*D C)*z + D C := by
  have hU : Primes (P ∪ Q) := fun p h => (mem_union.mp h).elim (hp p) (hq p)
  have hc : Primes C := hU.sub (by rw [hu]; exact subset_insert _ _)
  have hm : z ∈ P ∪ Q := by rw [hu]; simp
  have hn : z ≤ N C := by
    rcases mem_union.mp hm with h|h
    · exact last_le hp hq e hc hu h
    · exact last_le hq hp (by rw [mul_comm,e]) hc (by rw [union_comm,hu]) h
  refine ⟨hc,hU z hm,hn,?_⟩
  have he : (P ∪ Q).erase z = C := by rw [hu, erase_insert hz]
  have h1 := splitN hU hm
  have h2 := splitD hm
  have hd : D (P ∪ Q) = D P * D Q := prod_union (separated hp hq e)
  rw [he, unionN hp hq e] at h1
  rw [he, hd] at h2
  nlinarith only [h1,h2]

theorem tail_range {n d z s : ℕ} (hd : 0 < d) (hz : z ≤ n)
    (he : s^2 = (n+2*d)*z+d) : s < n+2*d := by
  have hm : (n+2*d)*z ≤ (n+2*d)*n := Nat.mul_le_mul_left _ hz
  by_contra! h
  have h1 := Nat.pow_le_pow_left h 2
  nlinarith [show 1 ≤ d by omega]

theorem reject_tail {s a d z : ℕ} (ha : 0 < a) (he : s^2 = a*z + d) (hp : Nat.Prime z)
    (c m : ℕ) (test : s^2 = a*c+d ∧ m ∣ c ∧ m ≠ 1 ∧ m ≠ c) : False := by
  obtain ⟨hr,hm,h1,h2⟩ := test
  have hzc : z = c := Nat.eq_of_mul_eq_mul_left ha (Nat.add_right_cancel (he.symm.trans hr))
  subst z
  exact ((Nat.dvd_prime hp).mp hm).elim h1 h2

end E307

/-! All the roots of the first square equation modulo a product of two primes. -/
namespace E307

theorem two_roots {p a b d s : ℕ} (hp : Nat.Prime p)
    (ha : a^2 % p = d % p) (hb : b^2 % p = d % p) (hne : a%p ≠ b%p)
    (hs : s^2 % p = d % p) : s ≡ a [MOD p] ∨ s ≡ b [MOD p] := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have h1 := (ZMod.natCast_eq_natCast_iff' (s^2) (a^2) p).mpr (hs.trans ha.symm)
  have h2 := (ZMod.natCast_eq_natCast_iff' (b^2) (a^2) p).mpr (hb.trans ha.symm)
  rw [Nat.cast_pow, Nat.cast_pow, sq_eq_sq_iff_eq_or_eq_neg] at h1 h2
  have hn : (b : ZMod p) ≠ a := fun h =>
    hne ((ZMod.natCast_eq_natCast_iff' a b p).mp h.symm)
  rcases h1 with h|h
  · exact Or.inl ((ZMod.natCast_eq_natCast_iff _ _ _).mp h)
  · exact Or.inr ((ZMod.natCast_eq_natCast_iff _ _ _).mp (h.trans (h2.resolve_left hn).symm))

abbrev Grid (p q d a b c e : ℕ) : Prop :=
    p ≠ q ∧ a < p*q ∧ b < p*q ∧ c < p*q ∧ e < p*q ∧
    a^2%p = d%p ∧ c^2%p = d%p ∧ a%p ≠ c%p ∧
    a^2%q = d%q ∧ b^2%q = d%q ∧ a%q ≠ b%q ∧
    a%p = b%p ∧ a%q = c%q ∧ c%p = e%p ∧ b%q = e%q

theorem grid_roots {p q d s a b c e : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (test : Grid p q d a b c e) (hlt : s < p*q) (hs : s^2 ≡ d [MOD p*q]) :
    s = a ∨ s = b ∨ s = c ∨ s = e := by
  obtain ⟨hne,la,lb,lc,le',ap,cp,ac,aq,bq,ab,h1,h2,h3,h4⟩ := test
  have hc := (Nat.coprime_primes hp hq).mpr hne
  have hp' := hs.of_dvd (dvd_mul_right p q)
  have hq' := hs.of_dvd (dvd_mul_left q p)
  have norm : ∀ r : ℕ, r < p*q → s ≡ r [MOD p] → s ≡ r [MOD q] → s = r :=
    fun r hr hu hv => ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hu,hv⟩).eq_of_lt_of_lt hlt hr
  rcases two_roots hp ap cp ac hp' with h|h <;> rcases two_roots hq aq bq ab hq' with i|i
  · exact Or.inl (norm a la h i)
  · exact Or.inr (Or.inl (norm b lb (h.trans h1) i))
  · exact Or.inr (Or.inr (Or.inl (norm c lc h (i.trans h2))))
  · exact Or.inr (Or.inr (Or.inr (norm e le' (h.trans h3) (i.trans h4))))

theorem residue_of_tail {s z a d : ℕ} (he : s^2 = a*z+d) : s^2 ≡ d [MOD a] := by
  change s^2 % a = d%a
  rw [he, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]

end E307

/-! Generated by fixed/genpratt.py. -/
namespace E307.Cert
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem pr109 : Nat.Prime 109 :=
  certify 109 6 7 [2, 2, 3, 3, 3]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 3) nil_primes)))))
    (by decide +kernel) (by decide +kernel)

theorem pr127 : Nat.Prime 127 :=
  certify 127 3 7 [2, 3, 3, 7]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 7) nil_primes))))
    (by decide +kernel) (by decide +kernel)

theorem pr173 : Nat.Prime 173 :=
  certify 173 2 8 [2, 2, 43]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 43) nil_primes)))
    (by decide +kernel) (by decide +kernel)

theorem pr181 : Nat.Prime 181 :=
  certify 181 2 8 [2, 2, 3, 3, 5]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 5) nil_primes)))))
    (by decide +kernel) (by decide +kernel)

theorem pr233 : Nat.Prime 233 :=
  certify 233 3 8 [2, 2, 2, 29]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 29) nil_primes))))
    (by decide +kernel) (by decide +kernel)

theorem pr257 : Nat.Prime 257 :=
  certify 257 3 9 [2, 2, 2, 2, 2, 2, 2, 2]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) nil_primes))))))))
    (by decide +kernel) (by decide +kernel)

theorem pr269 : Nat.Prime 269 :=
  certify 269 2 9 [2, 2, 67]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 67) nil_primes)))
    (by decide +kernel) (by decide +kernel)

theorem pr277 : Nat.Prime 277 :=
  certify 277 5 9 [2, 2, 3, 23]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 23) nil_primes))))
    (by decide +kernel) (by decide +kernel)

theorem pr307 : Nat.Prime 307 :=
  certify 307 5 9 [2, 3, 3, 17]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 17) nil_primes))))
    (by decide +kernel) (by decide +kernel)

theorem pr347 : Nat.Prime 347 :=
  certify 347 2 9 [2, 173]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime pr173 nil_primes))
    (by decide +kernel) (by decide +kernel)

theorem pr349 : Nat.Prime 349 :=
  certify 349 2 9 [2, 2, 3, 29]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 29) nil_primes))))
    (by decide +kernel) (by decide +kernel)

theorem pr367 : Nat.Prime 367 :=
  certify 367 6 9 [2, 3, 61]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 61) nil_primes)))
    (by decide +kernel) (by decide +kernel)

theorem pr409 : Nat.Prime 409 :=
  certify 409 21 9 [2, 2, 2, 3, 17]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 17) nil_primes)))))
    (by decide +kernel) (by decide +kernel)

theorem pr509 : Nat.Prime 509 :=
  certify 509 2 9 [2, 2, 127]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime pr127 nil_primes)))
    (by decide +kernel) (by decide +kernel)

theorem pr521 : Nat.Prime 521 :=
  certify 521 3 10 [2, 2, 2, 5, 13]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 5) (cons_prime (by decide +kernel : Nat.Prime 13) nil_primes)))))
    (by decide +kernel) (by decide +kernel)

theorem pr577 : Nat.Prime 577 :=
  certify 577 5 10 [2, 2, 2, 2, 2, 2, 3, 3]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 3) nil_primes))))))))
    (by decide +kernel) (by decide +kernel)

theorem pr631 : Nat.Prime 631 :=
  certify 631 3 10 [2, 3, 3, 5, 7]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 5) (cons_prime (by decide +kernel : Nat.Prime 7) nil_primes)))))
    (by decide +kernel) (by decide +kernel)

theorem pr919 : Nat.Prime 919 :=
  certify 919 7 10 [2, 3, 3, 3, 17]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 17) nil_primes)))))
    (by decide +kernel) (by decide +kernel)

theorem pr1019 : Nat.Prime 1019 :=
  certify 1019 2 10 [2, 509]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime pr509 nil_primes))
    (by decide +kernel) (by decide +kernel)

theorem pr1637 : Nat.Prime 1637 :=
  certify 1637 2 11 [2, 2, 409]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime pr409 nil_primes)))
    (by decide +kernel) (by decide +kernel)

theorem pr2039 : Nat.Prime 2039 :=
  certify 2039 7 11 [2, 1019]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime pr1019 nil_primes))
    (by decide +kernel) (by decide +kernel)

theorem pr3361 : Nat.Prime 3361 :=
  certify 3361 22 12 [2, 2, 2, 2, 2, 3, 5, 7]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 5) (cons_prime (by decide +kernel : Nat.Prime 7) nil_primes))))))))
    (by decide +kernel) (by decide +kernel)

theorem pr3491 : Nat.Prime 3491 :=
  certify 3491 2 12 [2, 5, 349]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 5) (cons_prime pr349 nil_primes)))
    (by decide +kernel) (by decide +kernel)

theorem pr3677 : Nat.Prime 3677 :=
  certify 3677 2 12 [2, 2, 919]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime pr919 nil_primes)))
    (by decide +kernel) (by decide +kernel)

theorem pr3943 : Nat.Prime 3943 :=
  certify 3943 3 12 [2, 3, 3, 3, 73]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 73) nil_primes)))))
    (by decide +kernel) (by decide +kernel)

theorem pr4831 : Nat.Prime 4831 :=
  certify 4831 3 13 [2, 3, 5, 7, 23]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 5) (cons_prime (by decide +kernel : Nat.Prime 7) (cons_prime (by decide +kernel : Nat.Prime 23) nil_primes)))))
    (by decide +kernel) (by decide +kernel)

theorem pr6983 : Nat.Prime 6983 :=
  certify 6983 5 13 [2, 3491]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime pr3491 nil_primes))
    (by decide +kernel) (by decide +kernel)

theorem pr9157 : Nat.Prime 9157 :=
  certify 9157 6 14 [2, 2, 3, 7, 109]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 7) (cons_prime pr109 nil_primes)))))
    (by decide +kernel) (by decide +kernel)

theorem pr11299 : Nat.Prime 11299 :=
  certify 11299 3 14 [2, 3, 7, 269]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 7) (cons_prime pr269 nil_primes))))
    (by decide +kernel) (by decide +kernel)

theorem pr15773 : Nat.Prime 15773 :=
  certify 15773 2 14 [2, 2, 3943]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime pr3943 nil_primes)))
    (by decide +kernel) (by decide +kernel)

theorem pr31547 : Nat.Prime 31547 :=
  certify 31547 2 15 [2, 15773]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime pr15773 nil_primes))
    (by decide +kernel) (by decide +kernel)

theorem pr40093 : Nat.Prime 40093 :=
  certify 40093 2 16 [2, 2, 3, 13, 257]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 13) (cons_prime pr257 nil_primes)))))
    (by decide +kernel) (by decide +kernel)

theorem pr42841 : Nat.Prime 42841 :=
  certify 42841 23 16 [2, 2, 2, 3, 3, 5, 7, 17]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 5) (cons_prime (by decide +kernel : Nat.Prime 7) (cons_prime (by decide +kernel : Nat.Prime 17) nil_primes))))))))
    (by decide +kernel) (by decide +kernel)

theorem pr43321 : Nat.Prime 43321 :=
  certify 43321 13 16 [2, 2, 2, 3, 5, 19, 19]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 5) (cons_prime (by decide +kernel : Nat.Prime 19) (cons_prime (by decide +kernel : Nat.Prime 19) nil_primes)))))))
    (by decide +kernel) (by decide +kernel)

theorem pr51479 : Nat.Prime 51479 :=
  certify 51479 7 16 [2, 7, 3677]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 7) (cons_prime pr3677 nil_primes)))
    (by decide +kernel) (by decide +kernel)

theorem pr69193 : Nat.Prime 69193 :=
  certify 69193 10 17 [2, 2, 2, 3, 3, 31, 31]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 31) (cons_prime (by decide +kernel : Nat.Prime 31) nil_primes)))))))
    (by decide +kernel) (by decide +kernel)

theorem pr142223 : Nat.Prime 142223 :=
  certify 142223 5 18 [2, 17, 47, 89]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 17) (cons_prime (by decide +kernel : Nat.Prime 47) (cons_prime (by decide +kernel : Nat.Prime 89) nil_primes))))
    (by decide +kernel) (by decide +kernel)

theorem pr165887 : Nat.Prime 165887 :=
  certify 165887 5 18 [2, 7, 17, 17, 41]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 7) (cons_prime (by decide +kernel : Nat.Prime 17) (cons_prime (by decide +kernel : Nat.Prime 17) (cons_prime (by decide +kernel : Nat.Prime 41) nil_primes)))))
    (by decide +kernel) (by decide +kernel)

theorem pr200381 : Nat.Prime 200381 :=
  certify 200381 2 18 [2, 2, 5, 43, 233]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 5) (cons_prime (by decide +kernel : Nat.Prime 43) (cons_prime pr233 nil_primes)))))
    (by decide +kernel) (by decide +kernel)

theorem pr587549 : Nat.Prime 587549 :=
  certify 587549 2 20 [2, 2, 13, 11299]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 13) (cons_prime pr11299 nil_primes))))
    (by decide +kernel) (by decide +kernel)

theorem pr876041 : Nat.Prime 876041 :=
  certify 876041 3 20 [2, 2, 2, 5, 11, 11, 181]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 5) (cons_prime (by decide +kernel : Nat.Prime 11) (cons_prime (by decide +kernel : Nat.Prime 11) (cons_prime pr181 nil_primes)))))))
    (by decide +kernel) (by decide +kernel)

theorem pr5216273 : Nat.Prime 5216273 :=
  certify 5216273 3 23 [2, 2, 2, 2, 97, 3361]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 97) (cons_prime pr3361 nil_primes))))))
    (by decide +kernel) (by decide +kernel)

theorem pr24892393 : Nat.Prime 24892393 :=
  certify 24892393 5 25 [2, 2, 2, 3, 7, 7, 61, 347]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 7) (cons_prime (by decide +kernel : Nat.Prime 7) (cons_prime (by decide +kernel : Nat.Prime 61) (cons_prime pr347 nil_primes))))))))
    (by decide +kernel) (by decide +kernel)

theorem pr31297639 : Nat.Prime 31297639 :=
  certify 31297639 3 25 [2, 3, 5216273]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime pr5216273 nil_primes)))
    (by decide +kernel) (by decide +kernel)

theorem pr374767121 : Nat.Prime 374767121 :=
  certify 374767121 3 29 [2, 2, 2, 2, 5, 7, 13, 51479]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 5) (cons_prime (by decide +kernel : Nat.Prime 7) (cons_prime (by decide +kernel : Nat.Prime 13) (cons_prime pr51479 nil_primes))))))))
    (by decide +kernel) (by decide +kernel)

theorem pr588234329 : Nat.Prime 588234329 :=
  certify 588234329 3 30 [2, 2, 2, 11, 47, 142223]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 11) (cons_prime (by decide +kernel : Nat.Prime 47) (cons_prime pr142223 nil_primes))))))
    (by decide +kernel) (by decide +kernel)

theorem pr1383849983 : Nat.Prime 1383849983 :=
  certify 1383849983 5 31 [2, 31, 521, 42841]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 31) (cons_prime pr521 (cons_prime pr42841 nil_primes))))
    (by decide +kernel) (by decide +kernel)

theorem pr3084745723 : Nat.Prime 3084745723 :=
  certify 3084745723 2 32 [2, 3, 19, 19, 37, 61, 631]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 19) (cons_prime (by decide +kernel : Nat.Prime 19) (cons_prime (by decide +kernel : Nat.Prime 37) (cons_prime (by decide +kernel : Nat.Prime 61) (cons_prime pr631 nil_primes)))))))
    (by decide +kernel) (by decide +kernel)

theorem pr4250470501 : Nat.Prime 4250470501 :=
  certify 4250470501 10 32 [2, 2, 3, 3, 5, 5, 5, 577, 1637]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 5) (cons_prime (by decide +kernel : Nat.Prime 5) (cons_prime (by decide +kernel : Nat.Prime 5) (cons_prime pr577 (cons_prime pr1637 nil_primes)))))))))
    (by decide +kernel) (by decide +kernel)

theorem pr5476554179 : Nat.Prime 5476554179 :=
  certify 5476554179 2 33 [2, 31, 2039, 43321]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 31) (cons_prime pr2039 (cons_prime pr43321 nil_primes))))
    (by decide +kernel) (by decide +kernel)

theorem pr24469577213 : Nat.Prime 24469577213 :=
  certify 24469577213 2 35 [2, 2, 6983, 876041]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime pr6983 (cons_prime pr876041 nil_primes))))
    (by decide +kernel) (by decide +kernel)

theorem pr114862335131 : Nat.Prime 114862335131 :=
  certify 114862335131 2 37 [2, 5, 367, 31297639]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 5) (cons_prime pr367 (cons_prime pr31297639 nil_primes))))
    (by decide +kernel) (by decide +kernel)

theorem pr133707585357461 : Nat.Prime 133707585357461 :=
  certify 133707585357461 3 47 [2, 2, 5, 4831, 1383849983]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 5) (cons_prime pr4831 (cons_prime pr1383849983 nil_primes)))))
    (by decide +kernel) (by decide +kernel)

theorem pr1688992512106012013 : Nat.Prime 1688992512106012013 :=
  certify 1688992512106012013 2 61 [2, 2, 47, 67, 31547, 4250470501]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 47) (cons_prime (by decide +kernel : Nat.Prime 67) (cons_prime pr31547 (cons_prime pr4250470501 nil_primes))))))
    (by decide +kernel) (by decide +kernel)

theorem pr32296480290479334487 : Nat.Prime 32296480290479334487 :=
  certify 32296480290479334487 3 65 [2, 3, 577, 24892393, 374767121]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime pr577 (cons_prime pr24892393 (cons_prime pr374767121 nil_primes)))))
    (by decide +kernel) (by decide +kernel)

theorem pr42964652118311775081913 : Nat.Prime 42964652118311775081913 :=
  certify 42964652118311775081913 10 76 [2, 2, 2, 3, 11, 40093, 165887, 24469577213]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 11) (cons_prime pr40093 (cons_prime pr165887 (cons_prime pr24469577213 nil_primes))))))))
    (by decide +kernel) (by decide +kernel)

theorem pr482120797542688180950573295769 : Nat.Prime 482120797542688180950573295769 :=
  certify 482120797542688180950573295769 3 99 [2, 2, 2, 7, 200381, 42964652118311775081913]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 7) (cons_prime pr200381 (cons_prime pr42964652118311775081913 nil_primes))))))
    (by decide +kernel) (by decide +kernel)

theorem pr557832992550058754500480128709 : Nat.Prime 557832992550058754500480128709 :=
  certify 557832992550058754500480128709 6 99 [2, 2, 3, 11, 79, 277, 307, 5476554179, 114862335131]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime (by decide +kernel : Nat.Prime 11) (cons_prime (by decide +kernel : Nat.Prime 79) (cons_prime pr277 (cons_prime pr307 (cons_prime pr5476554179 (cons_prime pr114862335131 nil_primes)))))))))
    (by decide +kernel) (by decide +kernel)

theorem pr385696638034150544760458636615201 : Nat.Prime 385696638034150544760458636615201 :=
  certify 385696638034150544760458636615201 3 109 [2, 2, 2, 2, 2, 5, 5, 482120797542688180950573295769]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 5) (cons_prime (by decide +kernel : Nat.Prime 5) (cons_prime pr482120797542688180950573295769 nil_primes))))))))
    (by decide +kernel) (by decide +kernel)

theorem pr593437311618743751620306764756005078895973601013884810637 : Nat.Prime 593437311618743751620306764756005078895973601013884810637 :=
  certify 593437311618743751620306764756005078895973601013884810637 6 189 [2, 2, 3, 9157, 69193, 587549, 588234329, 133707585357461, 1688992512106012013]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 3) (cons_prime pr9157 (cons_prime pr69193 (cons_prime pr587549 (cons_prime pr588234329 (cons_prime pr133707585357461 (cons_prime pr1688992512106012013 nil_primes)))))))))
    (by decide +kernel) (by decide +kernel)

theorem pr945952647286843287573421034499336808981479922028581221110433720552499280059844036597393 : Nat.Prime 945952647286843287573421034499336808981479922028581221110433720552499280059844036597393 :=
  certify 945952647286843287573421034499336808981479922028581221110433720552499280059844036597393 3 289 [2, 2, 2, 2, 3084745723, 32296480290479334487, 593437311618743751620306764756005078895973601013884810637]
    (by decide +kernel) (by decide +kernel)
    (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime (by decide +kernel : Nat.Prime 2) (cons_prime pr3084745723 (cons_prime pr32296480290479334487 (cons_prime pr593437311618743751620306764756005078895973601013884810637 nil_primes)))))))
    (by decide +kernel) (by decide +kernel)

end E307.Cert

/-! Generated by fixed/gencore.py. The fresh prime z has no imposed bound. -/
namespace E307
open Finset Cert
set_option maxHeartbeats 5000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 4096

theorem exclude_1471 (P Q : Finset ℕ) (z : ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (hfresh : z ∉ fixedCore 1471) (hu : P ∪ Q = insert z (fixedCore 1471))
    (he : (∑ p ∈ P, 1 / (p : ℚ)) * (∑ q ∈ Q, 1 / (q : ℚ)) = 1) :
    False := by
  obtain ⟨hc,hz,hl,hs⟩ := tail_equations hp hq he hfresh hu
  obtain ⟨hd,hn⟩ := fixedValues (d := 131823566366135578563807064629515875356761232091572031415384523968179238282887811109441335405638960066027794414723510)
    (n := 264036463314398851197616748114106789417503631918350979777528714263101372552555317710142000259651053754995766224408617) hc (by decide +kernel) (by decide +kernel)
  rw [hn] at hl
  rw [hd,hn] at hs
  have hlt := tail_range (by decide +kernel) hl hs
  have hmod := residue_of_tail hs
  have hx : 264036463314398851197616748114106789417503631918350979777528714263101372552555317710142000259651053754995766224408617 + 2*131823566366135578563807064629515875356761232091572031415384523968179238282887811109441335405638960066027794414723510 =
      557832992550058754500480128709 * 945952647286843287573421034499336808981479922028581221110433720552499280059844036597393 := by decide +kernel
  rw [hx] at hlt hmod
  have cases4 := grid_roots (a := 139863083445633380612955717730518842250509620065460399735644908345056960538610946044794727885919839777243868210829432)
    (b := 162172232121293375339165891742789827451823036770700086180209483829484060183815362121891683774258447701786976816252575)
    (c := 365511363925376632986064985630348712679203059330794956428088278369975788934515577807132987296670526185264378237603062)
    (e := 387820512601036627712275159642619697880516476036034642872652853854402888579719993884229943185009134109807486843026205)
    pr557832992550058754500480128709 pr945952647286843287573421034499336808981479922028581221110433720552499280059844036597393
    (by decide +kernel) hlt hmod
  rcases cases4 with h | h | h | h
  · rw [h] at hs
    exact reject_tail (by decide +kernel) hs hz
      37070855068214227914738811558139202248165243977063215918757387419194363440909102496529563301372387155334836649892322 2 (by decide +kernel)
  · rw [h] at hs
    exact reject_tail (by decide +kernel) hs hz
      49840156238013164084194461584034110331521911004127441554855434599885071698921077120542953131613981626937692264676895 5 (by decide +kernel)
  · rw [h] at hs
    exact reject_tail (by decide +kernel) hs hz
      253179288042096421731093555471592995558901933564222311802734229140376800449621292805784256654026060110415093686027382 2 (by decide +kernel)
  · rw [h] at hs
    exact reject_tail (by decide +kernel) hs hz
      285028284223617475014058253470240057878172099947637459055765332928540291482018150335964778600461681487898455282089095 3 (by decide +kernel)

end E307
#print axioms E307.exclude_1471

namespace E307
open Finset Cert
set_option maxHeartbeats 5000000
set_option maxRecDepth 64000

/-- A divisor on which the constant term is a nonsquare suffices, uniformly in z. -/
theorem nonresidue {p s d : ℕ} (hp : Nat.Prime p) (hs : s^2 ≡ d [MOD p])
    (k : ℕ) (test : 2*((p-1)/2) = p-1 ∧ (p-1)/2 < 2^k ∧ ¬ p ∣ d ∧
      modPow d p k ((p-1)/2) % p ≠ 1) : False := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨he,hk,hn,hm⟩ := test
  have hh := (ZMod.natCast_eq_natCast_iff (s^2) d p).mpr hs
  rw [Nat.cast_pow] at hh
  have hz : (s : ZMod p) ≠ 0 := by
    intro h
    apply hn
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [← hh,h]
    simp
  have hw : (modPow d p k ((p-1)/2) : ZMod p) = (↑(1 : ℕ) : ZMod p) := by
    rw [modPow_spec d p _ _ hk, ← hh, ← pow_mul, he, Nat.cast_one]
    exact ZMod.pow_card_sub_one_eq_one (p := p) hz
  have hd := (ZMod.natCast_eq_natCast_iff' _ 1 p).mp hw
  rw [Nat.mod_eq_of_lt hp.one_lt] at hd
  exact hm hd

/-- No choice of the fresh prime can complete this 60-prime core. -/
theorem exclude_1087 (P Q : Finset ℕ) (z : ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (hfresh : z ∉ fixedCore 1087) (hu : P ∪ Q = insert z (fixedCore 1087))
    (he : (∑ p ∈ P, 1 / (p : ℚ)) * (∑ q ∈ Q, 1 / (q : ℚ)) = 1) :
    False := by
  obtain ⟨hc,_,_,hs⟩ := tail_equations hp hq he hfresh hu
  obtain ⟨hd,hn⟩ := fixedValues
    (d := 97411432114200798027775852652810167581780733707368319611504403503338431008496975306568818209333480347907690366284470)
    (n := 195133954967371506480180446235221472334875206249919591250834529248440538933991856687102125628441197084567313385438889)
    hc (by decide +kernel) (by decide +kernel)
  rw [hd,hn] at hs
  exact nonresidue pr385696638034150544760458636615201
    ((residue_of_tail hs).of_dvd (by decide +kernel)) 110 (by decide +kernel)
end E307
#print axioms E307.exclude_1087

/-! Algebra underlying the two finite searches. None of their outputs are
    imported into the unconditional theorems. -/
namespace E307
open Finset
set_option maxHeartbeats 1200000

/-- The local congruence used in the search with a single fresh prime. -/
theorem local_square {P Q : Bag} (hp : Primes P) (hq : Primes Q)
    (e : mass P * mass Q = 1) {p : ℕ} (hm : p ∈ P) :
    N Q ≡ p * D Q [MOD p^2] := by
  have hh : p * D Q = N Q + p^2 * N (P.erase p) := by
    rw [exchange hp hq e, ← exchange hq hp (by rw [mul_comm,e]), splitN hp hm, ← splitD hm]
    ring
  rw [hh]
  show N Q % p^2 = (N Q + p^2 * N (P.erase p)) % p^2
  rw [Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod]

def Local (G H : Bag) : Prop := ∀ p ∈ G, N H ≡ p * D H [MOD p^2]

theorem one_split {P Q W : Bag} {z : ℕ} (hp : Primes P) (hq : Primes Q)
    (e : mass P * mass Q = 1) (hz : z ∈ P) (hf : z ∉ W) (hu : P ∪ Q = insert z W) :
    ∃ G H : Bag, G ∪ H = W ∧ Disjoint G H ∧ Local G H ∧ N H = D G * z ∧
    D H = z*N G + D G := by
  have hd := separated hp hq e
  refine ⟨P.erase z,Q,?_,hd.mono_left (erase_subset z P),?_,?_,?_⟩
  · have hn := disjoint_left.mp hd hz
    ext p
    have h : p ∈ P ∪ Q ↔ p ∈ insert z W := by rw [hu]
    simp only [mem_union,mem_insert] at h
    simp only [mem_union,mem_erase]
    by_cases he : p = z
    · subst p; simp [hf,hn]
    · tauto
  · exact fun _ h => local_square hp hq e (mem_erase.mp h).2
  · rw [splitD hz, exchange hq hp (by rw [mul_comm,e])]
  · rw [exchange hp hq e,splitN hp hz]

def det (G H : Bag) := D G * D H - N G * N H

def ArithmeticTest (G H : Bag) : Prop :=
  D G ∣ N H ∨ D H ∣ N G ∨
  (det G H ∣ D H ^ 2 + D G * N H ∧ det G H ∣ D G ^ 2 + D H * N G)

theorem ArithmeticTest.flip {G H : Bag} (h : ArithmeticTest G H) : ArithmeticTest H G := by
  have ht : det G H = det H G := by unfold det; rw [mul_comm (D G),mul_comm (N G)]
  unfold ArithmeticTest at h ⊢
  rw [ht] at h
  tauto

theorem opposite_dvd {g h n m u v : ℕ} (h1 : h*v = u*n + g) (h2 : g*u = v*m + h) :
    g*h - n*m ∣ h^2 + g*m := by
  have he : g*h*u = h^2 + g*m + n*m*u := by
    calc
      _ = h*(g*u) := by ring
      _ = (h*v)*m + h^2 := by rw [h2]; ring
      _ = _ := by rw [h1]; ring
  exact ⟨u, by rw [Nat.sub_mul, he, Nat.add_sub_cancel]⟩

theorem opposite_test {P Q G H : Bag} {u v : ℕ} (hp : Primes P) (hq : Primes Q)
    (e : mass P * mass Q = 1) (hu : u ∈ P) (hv : v ∈ Q)
    (eg : P.erase u = G) (eh : Q.erase v = H) : ArithmeticTest G H := by
  have h1 : D H*v = u*N G + D G := by
    rw [← eg,← eh,splitD hv,exchange hp hq e,splitN hp hu]
  have h2 : D G*u = v*N H + D H := by
    rw [← eg,← eh,splitD hu,exchange hq hp (by rw [mul_comm,e]),splitN hq hv]
  refine Or.inr (Or.inr ⟨opposite_dvd h1 h2,?_⟩)
  unfold det
  rw [mul_comm (D G) (D H),mul_comm (N G) (N H)]
  exact opposite_dvd h2 h1

theorem restrict_one {P Q W : Bag} {u v : ℕ} (hd : Disjoint P Q)
    (hu : u ∉ W) (_hv : v ∉ W) (h : P ∪ Q = insert u (insert v W))
    (_hp : u ∈ P) (hq : v ∈ Q) : P.erase u = P ∩ W := by
  ext p
  simp only [mem_erase,mem_inter]
  constructor
  · rintro ⟨hn,hm⟩
    have ht : p ∈ P ∪ Q := mem_union_left _ hm
    rw [h,mem_insert,mem_insert] at ht
    exact ⟨hm,(ht.resolve_left hn).resolve_left (fun he => disjoint_left.mp hd (he ▸ hm) hq)⟩
  · rintro ⟨hm,hw⟩
    exact ⟨fun he => hu (he ▸ hw),hm⟩

theorem restrict_none {P Q W : Bag} {u v : ℕ} (hd : Disjoint P Q)
    (h : P ∪ Q = insert u (insert v W)) (hp : u ∈ P) (hp' : v ∈ P) : Q ∩ W = Q := by
  apply inter_eq_left.mpr
  intro p hm
  have ht : p ∈ P ∪ Q := mem_union_right _ hm
  rw [h,mem_insert,mem_insert] at ht
  exact (ht.resolve_left (fun he => disjoint_left.mp hd hp (he ▸ hm))).resolve_left
    (fun he => disjoint_left.mp hd hp' (he ▸ hm))

theorem test_two {P Q W : Bag} {u v : ℕ} (hp : Primes P) (hq : Primes Q)
    (e : mass P * mass Q = 1) (hu : u ∉ W) (hv : v ∉ W)
    (h : P ∪ Q = insert u (insert v W)) : ArithmeticTest (P ∩ W) (Q ∩ W) := by
  have hd := separated hp hq e
  have hu' : u ∈ P ∪ Q := by rw [h]; simp
  have hv' : v ∈ P ∪ Q := by rw [h]; simp
  have h' : Q ∪ P = insert v (insert u W) := by rw [union_comm,h,insert_comm]
  rcases mem_union.mp hu' with hpu | hqu <;> rcases mem_union.mp hv' with hpv | hqv
  · left
    rw [restrict_none hd h hpu hpv, ← exchange hq hp (by rw [mul_comm,e])]
    exact prod_dvd_prod_of_subset _ _ _ inter_subset_left
  · exact opposite_test hp hq e hpu hqv (restrict_one hd hu hv h hpu hqv)
      (restrict_one hd.symm hv hu h' hqv hpu)
  · exact (opposite_test hq hp (by rw [mul_comm,e]) hqu hpv
      (restrict_one hd.symm hu hv (by rw [union_comm,h]) hqu hpv)
      (restrict_one hd hv hu (by rw [h,insert_comm]) hpv hqu)).flip
  · right; left
    rw [restrict_none hd.symm h' hqv hqu, ← exchange hp hq e]
    exact prod_dvd_prod_of_subset _ _ _ inter_subset_left

end E307

/-! A certificate interface for the projected search. This proves a necessary
    condition and its interval filter. There is no axiom asserting that the
    C++ enumeration is complete. -/
namespace E307
open Finset
set_option maxHeartbeats 1400000

def NearSplit (W : Bag) (B : ℕ) : Prop :=
  ∃ G H : Bag, G ∪ H = W ∧ Disjoint G H ∧ mass G ≤ mass H ∧
    0 < 1 - mass G * mass H ∧ (1 - mass G * mass H) * B ≤ 12/5 ∧ ArithmeticTest G H

theorem mass_mono {X Y : Bag} (h : X ⊆ Y) : mass X ≤ mass Y := by
  apply Finset.sum_le_sum_of_subset_of_nonneg h
  intros
  positivity

theorem mass_two {P Q : Bag} (e : mass P * mass Q = 1) : 2 ≤ mass P + mass Q := by
  by_contra! hh
  have hp := mass_nonneg P
  have hq := mass_nonneg Q
  have ht : 0 < (2 - (mass P + mass Q)) * (2 + (mass P + mass Q)) :=
    mul_pos (by linarith) (by linarith)
  linarith only [sq_nonneg (mass P - mass Q), ht, e]

theorem removal_gap {x y X Y t s b : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ X)
    (hy' : y ≤ Y) (hxy : X*Y = 1) (hu : X+Y ≤ 20259/10000)
    (hm : x+y+(t+s) = X+Y) (ht : 0 < t) (hs : 0 < s)
    (hb : 0 < b) (htb : t ≤ 1/b) (hsb : s ≤ 1/b) :
    0 < 1-x*y ∧ (1-x*y)*b ≤ 12/5 := by
  constructor
  · have hposX : 0 < X := by
      have hn := hx.trans hx'
      exact lt_of_le_of_ne hn (by intro h; rw [← h] at hxy; norm_num at hxy)
    have hposY : 0 < Y := by
      have hn := hy.trans hy'
      exact lt_of_le_of_ne hn (by intro h; rw [← h] at hxy; norm_num at hxy)
    rcases lt_or_eq_of_le hx' with h|h
    · have a := mul_lt_mul_of_pos_right h hposY
      have c := mul_le_mul_of_nonneg_left hy' hx
      linarith only [a,c,hxy]
    · have h' : y < Y := by linarith only [h,hm,ht,hs]
      have a := mul_lt_mul_of_pos_left h' hposX
      rw [h]
      linarith only [a,hxy]
  · have hxl := reciprocal_gap (u := 84/100) hxy (hx.trans hx') hu (by norm_num) (by norm_num)
    have hyl := reciprocal_gap (u := 84/100) (x := Y) (y := X) (by rw [mul_comm,hxy]) (hy.trans hy')
      (show Y + X ≤ 20259/10000 by rwa [add_comm]) (by norm_num) (by norm_num)
    have v : X*Y-x*y ≤ (6/5)*(t+s) := by
      have a := mul_le_mul_of_nonneg_right (show Y ≤ 6/5 by linarith) (sub_nonneg.mpr hx')
      have c := mul_le_mul_of_nonneg_right (show x ≤ 6/5 by linarith) (sub_nonneg.mpr hy')
      linarith only [a,c,hm]
    have e1 := (le_div_iff₀ hb).mp htb
    have e2 := (le_div_iff₀ hb).mp hsb
    rw [hxy] at v
    linarith only [mul_le_mul_of_nonneg_right v hb.le,e1,e2]

/-- In any solution, after deleting any two primes at least B, the remaining
    59-set occurs in the enumerator, with a split passing the divisibility tests. -/
theorem necessary61 {P Q W : Bag} {u v B : ℕ} (hp : Primes P) (hq : Primes Q)
    (e : mass P * mass Q = 1) (hu : u ∉ W) (hv : v ∉ W) (hne : u ≠ v)
    (h : P ∪ Q = insert u (insert v W)) (hc : W.card = 59)
    (hb : 0 < B) (hbu : B ≤ u) (hbv : B ≤ v) :
    Primes W ∧ 2 - 2 / (B : ℚ) ≤ mass W ∧ NearSplit W B := by
  let G := P ∩ W
  let H := Q ∩ W
  have hd := separated hp hq e
  have hsub : W ⊆ P ∪ Q := by rw [h]; exact (subset_insert _ _).trans (subset_insert _ _)
  have hw : G ∪ H = W := by
    ext p
    simp only [G,H,mem_union,mem_inter]
    constructor
    · tauto
    · intro hh
      have := mem_union.mp (hsub hh)
      tauto
  have hd' : Disjoint G H := hd.mono inter_subset_left inter_subset_left
  have hh : Primes (P ∪ Q) := fun p hm => (mem_union.mp hm).elim (hp p) (hq p)
  have hU : (P ∪ Q).card ≤ 66 := by
    rw [h]
    have h1 := card_insert_le u (insert v W)
    have h2 := card_insert_le v W
    omega
  have hsum : mass P + mass Q < 20259/10000 := by
    have h1 := small66 hh hU
    exact (show mass (P ∪ Q) = mass P + mass Q from sum_union hd) ▸ h1
  have he : mass W + (1/(u : ℚ) + 1/(v : ℚ)) = mass P + mass Q := by
    have ht : mass (P ∪ Q) = mass P + mass Q := sum_union hd
    rw [h] at ht
    have hu' : u ∉ insert v W := by simp [hne,hu]
    unfold mass at ht ⊢
    rw [sum_insert hu',sum_insert hv] at ht
    linarith only [ht]
  have hb' : (0 : ℚ) < B := by exact_mod_cast hb
  have hub : (B : ℚ) ≤ u := by exact_mod_cast hbu
  have hvb : (B : ℚ) ≤ v := by exact_mod_cast hbv
  have hu1 := one_div_le_one_div_of_le hb' hub
  have hv1 := one_div_le_one_div_of_le hb' hvb
  refine ⟨hh.sub hsub, ?_, ?_⟩
  · rw [show (2 : ℚ)/B = 1/(B : ℚ) + 1/(B : ℚ) by ring]
    linarith only [mass_two e, he, hu1, hv1]
  have hmass : mass G + mass H = mass W := by
    calc
      _ = mass (G ∪ H) := (Finset.sum_union hd').symm
      _ = _ := by rw [hw]
  rw [← hmass] at he
  obtain ⟨h1,h2⟩ := removal_gap (mass_nonneg G) (mass_nonneg H)
    (mass_mono inter_subset_left) (mass_mono inter_subset_left) e hsum.le he
    (one_div_pos.mpr (hb'.trans_le hub)) (one_div_pos.mpr (hb'.trans_le hvb)) hb' hu1 hv1
  have har : ArithmeticTest G H := test_two hp hq e hu hv h
  rcases le_total (mass G) (mass H) with hl|hl
  · exact ⟨G,H,hw,hd',hl,h1,h2,har⟩
  · rw [mul_comm (mass G)] at h1 h2
    exact ⟨H,G,(union_comm H G).trans hw,hd'.symm,hl,h1,h2,har.flip⟩

/-- A rational bracketing rule: no square root needs to be trusted. -/
theorem bracket {x y lo hi b : ℚ} (hxy : x ≤ y) (hb : 0 < b)
    (h1 : 0 < 1-x*y) (h2 : (1-x*y)*b ≤ 12/5)
    (hl : 12/5 < (1-lo*(x+y-lo))*b) (hu : 1-hi*(x+y-hi) ≤ 0)
    (hord : lo ≤ hi) (hm : 2*hi ≤ x+y) : lo < x ∧ x < hi := by
  constructor
  · by_contra! h
    have hh := mul_nonneg (show 0 ≤ lo-x by linarith) (show 0 ≤ y-lo by linarith)
    have he : 1-lo*(x+y-lo) ≤ 1-x*y := by linarith only [hh]
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right he hb.le).trans h2)) hl
  · by_contra! h
    have hh := mul_nonneg (show 0 ≤ x-hi by linarith) (show 0 ≤ y-hi by linarith)
    linarith only [hh,h1,hu]

/-- Explicitly conditional consumer of the external finite computation. -/
theorem second_bound_of_complete_check (B : ℕ) (hb : 0 < B)
    (checked : ∀ W : Bag, W.card = 59 → Primes W → 2-2/(B : ℚ) ≤ mass W → ¬ NearSplit W B)
    {P Q W : Bag} {u v : ℕ} (hp : Primes P) (hq : Primes Q) (e : mass P * mass Q = 1)
    (hu : u ∉ W) (hv : v ∉ W) (hlt : u < v)
    (h : P ∪ Q = insert u (insert v W)) (hc : W.card = 59) : u < B := by
  by_contra! hbu
  obtain ⟨hp',hm,hs⟩ := necessary61 hp hq e hu hv hlt.ne h hc hb hbu (hbu.trans hlt.le)
  exact checked W hc hp' hm hs

end E307

#print axioms E307.necessary61
#print axioms E307.bracket
#print axioms E307.second_bound_of_complete_check

/-! The next case. These inequalities depend only on the Lean-checked
    tables, not on any output of the interval search. -/
namespace E307
open Finset
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1600000

theorem posM (p : ℕ) (hp : p ∈ M) : 0 < p := by
  have h := (fits (lo := 7) (hi := 1289) hp).1
  omega

theorem miss_prod {W : Bag} {k : ℕ} (h : (M \ W).card ≤ k) :
    D (M \ W) ≤ 1300^k := by
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 1300) h)
  apply prod_le_pow_card
  intro p hp
  have h' := (fits (lo := 7) (hi := 1289) (mem_sdiff.mp hp).1).2
  omega

theorem small_max_prod {Q : Bag} (hq : Primes Q) (hl : ∀ q ∈ Q, 7 ≤ q)
    (hc : Q.card ≤ 208) (hs : 119999/100000 ≤ mass Q) (hsmall : ∀ q ∈ Q, q ≤ 10^6) :
    D (M \ Q) ≤ 10^94 ∧ D (M \ Q) * D (Q \ M) ≤ 10^292 := by
  have hi : 175 ≤ (Q ∩ M).card := by
    by_contra! h
    have H := cut (lo := 7) (hi := 1061) (by decide) (by decide)
      (hq.sub (show Q ∩ M ⊆ Q from inter_subset_left)) (fun p hp => hl p (mem_inter.mp hp).1)
    rw [table1061.1] at H
    have H' := tail (A := Q \ M) (b := 1289) (by decide) (by
      intro p hp
      obtain ⟨hm, hn⟩ := mem_sdiff.mp hp
      exact le_of_not_gt (fun h' => hn (covers (hq p hm) (hl p hm) h')))
    have ha : ((Q ∩ M).card : ℚ) ≤ 174 := by exact_mod_cast (show (Q ∩ M).card ≤ 174 by omega)
    have hb : ((Q \ M).card : ℚ) + (Q ∩ M).card ≤ 208 := by
      exact_mod_cast (card_sdiff_add_card_inter Q M).trans_le hc
    push_cast at H H'
    linarith only [ha, hb, H, H', partsMass Q M, hs, table1061.2]
  have hm := card_sdiff_add_card_inter M Q
  rw [inter_comm, pool205.1] at hm
  have hh := miss_prod (show (M \ Q).card ≤ 30 by omega)
  have hx : D (Q \ M) ≤ (10^6)^33 := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)^6)
      (show (Q \ M).card ≤ 33 by have := card_sdiff_add_card_inter Q M; omega))
    apply prod_le_pow_card
    exact fun p hp => hsmall p (mem_sdiff.mp hp).1
  exact ⟨hh.trans (by decide +kernel), (Nat.mul_le_mul hh hx).trans (by decide +kernel)⟩

theorem large_max_prod {W : Bag} (hw : Primes W) (hl : ∀ p ∈ W, 7 ≤ p)
    (hc : W.card = 207) (hs : 119999/100000 ≤ mass W)
    (hsmall : ∀ p ∈ W, p ≤ 10^24) :
    D (M \ W) ≤ 10^57 ∧ D (M \ W) * D (W \ M) ≤ 10^131 := by
  let I := W ∩ M
  let X := W \ M
  let A := X.filter (· ≤ 5000)
  let B := X \ A
  let C := X ∩ A
  have hI : I ⊆ W := inter_subset_left
  have hX : X ⊆ W := sdiff_subset
  have hC : C ⊆ X := inter_subset_left
  have hB : B ⊆ X := sdiff_subset
  have hlC : ∀ p ∈ C, 1289 ≤ p := by
    intro p hp
    obtain ⟨hm, hn⟩ := mem_sdiff.mp (hC hp)
    exact le_of_not_gt (fun h' => hn (covers (hw p hm) (hl p hm) h'))
  have hbM := tail (A := B) (b := 5000) (by decide) (by
    intro p hp
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hp
    exact le_of_not_gt (fun h' => hn (mem_filter.mpr ⟨hm,h'.le⟩)))
  have hcount : B.card + C.card + I.card = 207 :=
    (congrArg (· + I.card) (card_sdiff_add_card_inter X A)).trans
      ((card_sdiff_add_card_inter W M).trans hc)
  have hcount' : (B.card : ℚ) + C.card + I.card = 207 := by exact_mod_cast hcount
  have hsum : 119999/100000 ≤ mass B + mass C + mass I := by
    change 119999/100000 ≤ mass (X \ A) + mass (X ∩ A) + mass (W ∩ M)
    rw [partsMass, show X = W \ M from rfl,partsMass]
    exact hs
  have hbc : B.card ≤ 2 := by
    by_contra! hh
    have hb : 3 ≤ (B.card : ℚ) := by exact_mod_cast (show 3 ≤ B.card by omega)
    have hrem : mass (W \ B) + mass B = mass W := by
      have h := partsMass W B
      rwa [show W ∩ B = B by ext p; exact ⟨fun h ↦ (mem_inter.mp h).2, fun h ↦ mem_inter.mpr ⟨hX (hB h),h⟩⟩] at h
    have hrem' : ((W \ B).card : ℚ) + B.card = 207 := by
      have h := card_sdiff_add_card_inter W B
      rw [show W ∩ B = B by ext p; exact ⟨fun h ↦ (mem_inter.mp h).2, fun h ↦ mem_inter.mpr ⟨hX (hB h),h⟩⟩, hc] at h
      exact_mod_cast h
    have HH := cut (lo := 7) (hi := 1280) (by decide) (by decide)
      (hw.sub (show W \ B ⊆ W from sdiff_subset)) (fun p hp => hl p (mem_sdiff.mp hp).1)
    rw [pool204.1] at HH
    push_cast at HH hbM
    linarith only [hrem,hrem', HH, pool204.2,hb,hbM,hs]
  have hmc : (M \ W).card + I.card = 205 := by
    have h := card_sdiff_add_card_inter M W
    rwa [inter_comm, pool205.1] at h
  have hp : D X ≤ (10^24)^B.card * 5000^C.card := by
    have h1 : D B ≤ (10^24)^B.card :=
      prod_le_pow_card _ _ _ (fun p hh => hsmall p (hX (hB hh)))
    have h2 : D C ≤ 5000^C.card := by
      apply prod_le_pow_card
      exact fun p hh => (mem_filter.mp (mem_inter.mp hh).2).2
    have he : D B * D C = D X := partsD X A
    exact he.symm.trans_le (Nat.mul_le_mul h1 h2)
  have hh : B.card = 0 ∨ B.card = 1 ∨ B.card = 2 := by omega
  rcases hh with e | e | e
  · have hi : 187 ≤ I.card := by
      by_contra! h
      have HI := cut (lo := 7) (hi := 1151) (by decide) (by decide)
        (hw.sub hI) (fun p h' => hl p (hI h'))
      have HC := cut (lo := 1289) (hi := 1451) (by decide) (by decide)
        (hw.sub (hC.trans hX)) hlC
      rw [table1151.1] at HI
      rw [table1451.1] at HC
      have ha : (I.card : ℚ) ≤ 186 := by exact_mod_cast (show I.card ≤ 186 by omega)
      have eh : (B.card : ℚ) = 0 := by exact_mod_cast e
      push_cast at HI HC
      linarith only [hcount', hsum, hbM, ha, eh, HI, HC, table1151.2, table1451.2]
    have hm := miss_prod (show (M \ W).card ≤ 18 by omega)
    rw [e] at hp
    have hx := hp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide : 0 < (5000 : ℕ)) (show C.card ≤ 20 by omega)))
    exact ⟨hm.trans (by decide +kernel), (Nat.mul_le_mul hm hx).trans (by decide +kernel)⟩
  · have hi : 190 ≤ I.card := by
      by_contra! h
      have HI := cut (lo := 7) (hi := 1171) (by decide) (by decide)
        (hw.sub hI) (fun p h' => hl p (hI h'))
      have HC := cut (lo := 1289) (hi := 1429) (by decide) (by decide)
        (hw.sub (hC.trans hX)) hlC
      rw [table1171.1] at HI
      rw [table1429.1] at HC
      have ha : (I.card : ℚ) ≤ 189 := by exact_mod_cast (show I.card ≤ 189 by omega)
      have eh : (B.card : ℚ) = 1 := by exact_mod_cast e
      push_cast at HI HC
      linarith only [hcount', hsum, hbM, ha, eh, HI, HC, table1171.2, table1429.2]
    have hm := miss_prod (show (M \ W).card ≤ 15 by omega)
    rw [e] at hp
    have hx := hp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide : 0 < (5000 : ℕ)) (show C.card ≤ 16 by omega)))
    exact ⟨hm.trans (by decide +kernel), (Nat.mul_le_mul hm hx).trans (by decide +kernel)⟩
  · have hi : 194 ≤ I.card := by
      by_contra! h
      have HI := cut (lo := 7) (hi := 1201) (by decide) (by decide)
        (hw.sub hI) (fun p h' => hl p (hI h'))
      have HC := cut (lo := 1289) (hi := 1381) (by decide) (by decide)
        (hw.sub (hC.trans hX)) hlC
      rw [table1201.1] at HI
      rw [table1381.1] at HC
      have ha : (I.card : ℚ) ≤ 193 := by exact_mod_cast (show I.card ≤ 193 by omega)
      have eh : (B.card : ℚ) = 2 := by exact_mod_cast e
      push_cast at HI HC
      linarith only [hcount', hsum, hbM, ha, eh, HI, HC, table1201.2, table1381.2]
    have hm := miss_prod (show (M \ W).card ≤ 11 by omega)
    rw [e] at hp
    have hx := hp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide : 0 < (5000 : ℕ)) (show C.card ≤ 11 by omega)))
    exact ⟨hm.trans (by decide +kernel), (Nat.mul_le_mul hm hx).trans (by decide +kernel)⟩

end E307

/-! If the size is 211 or 212 and one side has three primes, the other side
    would have two enormous primes and leave an extremal 206-set. The latter
    conclusion is unconditional. Only the last corollary requests a gap. -/
namespace E307
open Finset
set_option exponentiation.threshold 4096
set_option maxHeartbeats 2000000

def Rare206 (W : Bag) : Prop :=
  Primes W ∧ (∀ p ∈ W, 7 ≤ p) ∧ W.card = 206 ∧
  0 < 6/5 - mass W ∧ 6/5 - mass W < 1/10^23

theorem eliminate_small {Q : Bag} (hq : Primes Q) (hl : ∀ q ∈ Q, 7 ≤ q)
    (hc : Q.card ≤ 208) (hs : 119999/100000 ≤ mass Q)
    (he : (6 - 5 * mass Q) * (D Q : ℚ) = 36) (hsmall : ∀ p ∈ Q, p ≤ 10^6) : False := by
  obtain ⟨hh,ht⟩ := small_max_prod hq hl hc hs hsmall
  let t := D (M \ Q) * D (Q \ M)
  have ht0 : 0 < t := Nat.mul_pos
    (prod_pos (fun p hp => posM p (mem_sdiff.mp hp).1))
    (prod_pos (fun p hp => (hq p (mem_sdiff.mp hp).1).pos))
  have hc' : Clears (mass M) (mass Q) t := clear_sdiff posM (fun p hp => (hq p hp).pos)
  have hq' : 0 < 6 - 5 * mass Q :=
    pos_of_mul_pos_left (by rw [he]; norm_num) (posD' hq).le
  have hg := barrier more205.2.2 hc' ht0
    ((Nat.mul_le_mul_left 2 ht).trans (by decide +kernel)) hq'
  have hb : D Q ≤ 72 * 10^300 * t := by
    have h := mul_le_mul_of_nonneg_right hg (posD' hq).le
    rw [one_mul, mul_assoc (2 * ((10^300 : ℕ) : ℚ) * t), he] at h
    have h' : (D Q : ℚ) ≤ 72 * ((10^300 : ℕ) : ℚ) * (t : ℚ) := by linarith only [h]
    exact_mod_cast h'
  have hfin : D M ≤ 72 * 10^300 * (10^94)^2 := by
    apply Nat.le_of_mul_le_mul_right _ ht0
    have hbal : D M * t = D Q * D (M \ Q)^2 := prod_balance M Q
    rw [hbal]
    calc
      _ ≤ (72 * 10^300 * t) * (10^94)^2 := Nat.mul_le_mul hb (Nat.pow_le_pow_left hh 2)
      _ = _ := by ring
  exact (by decide +kernel : ¬(10^535 : ℕ) ≤ 72 * 10^300 * (10^94)^2) (pool205.2.1.trans hfin)

theorem huge_pair {P Q : Bag} (hp : Primes P) (hq : Primes Q) (h3 : P.card = 3)
    (e : mass P * mass Q = 1) (hc : (P ∪ Q).card ≤ 212) :
    Q.card = 208 ∧ ∃ z ∈ Q, ∃ y ∈ Q.erase z,
      10^24 < y ∧ y ≤ z ∧ Rare206 ((Q.erase z).erase y) := by
  obtain ⟨hpar,hl,hs,he⟩ := shapeQ hp hq h3 e hc
  have hn := three_force_211 P Q hp hq h3 e
  rw [card_union_of_disjoint (separated hp hq e)] at hn hc
  have h208 : Q.card = 208 := by omega
  refine ⟨h208,?_⟩
  obtain ⟨z,hz,hmax⟩ := exists_max_image Q (fun p => p) (card_pos.mp (by omega))
  have hz0 : 10^6 < z := by
    by_contra! hh
    exact eliminate_small hq hl h208.le hs he (fun p h => (hmax p h).trans hh)
  have hD : (10 : ℚ)^50 ≤ D Q := by
    have h0 : 2^208 ≤ D Q := h208 ▸ (Q.pow_card_le_prod (fun p => p) 2
      (fun p h => (hq p h).two_le))
    exact_mod_cast (show (10 : ℕ)^50 ≤ D Q from le_trans (by decide +kernel) h0)
  have hv : 0 < 6 - 5 * mass Q := pos_of_mul_pos_left (by rw [he]; norm_num) (posD' hq).le
  have hg : 6 - 5 * mass Q ≤ 36 / 10^50 := by
    have := mul_le_mul_of_nonneg_left hD hv.le
    apply (le_div_iff₀ (by norm_num : (0 : ℚ) < 10^50)).mpr
    exact this.trans_eq he
  let W := Q.erase z
  have hw : Primes W := hq.sub (erase_subset z Q)
  have hwc : W.card = 207 := by unfold W; rw [card_erase_of_mem hz, h208]
  have em : mass W + 1/(z : ℚ) = mass Q := splitMass hz
  have hw' : 119999/100000 ≤ mass W := by
    have h1 : 1/(z : ℚ) ≤ 1/10^6 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hz0.le)
    linarith only [em, hg, h1]
  have hlarge : ∃ y ∈ W, 10^24 < y := by
    by_contra! h
    obtain ⟨hH,hT⟩ := large_max_prod hw (fun p h' => hl p (mem_erase.mp h').2) hwc hw' h
    exact double_barrier hq he hz (Z := 10^269) hH hT more205.1 more205.2.1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨y,hy,hy'⟩ := hlarge
  have hyz : y ≤ z := hmax _ (mem_erase.mp hy).2
  have h1 : 1/(y : ℚ) ≤ 1/10^24 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hy'.le)
  have h2 : 1/(z : ℚ) ≤ 1/10^24 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hy'.le.trans hyz)
  refine ⟨z,hz,y,hy,hy',hyz,hw.sub (erase_subset y W),?_,?_,?_,?_⟩
  · exact fun p h' => hl p (mem_erase.mp (mem_erase.mp h').2).2
  · rw [card_erase_of_mem hy,hwc]
  · have ep := splitMass hy
    have hy0 : (0 : ℚ) < y := by exact_mod_cast (hw y hy).pos
    have hz' : (0 : ℚ) < z := by exact_mod_cast (hq z hz).pos
    change 0 < 6/5 - mass (W.erase y)
    linarith only [hv,ep,em,one_div_pos.mpr hy0,one_div_pos.mpr hz']
  · change 6/5 - mass (W.erase y) < 1/10^23
    linarith only [splitMass hy,em,hg,h1,h2]

/-- The C++ search checks precisely the remaining hypothesis.
    It is intentionally NOT assumed anywhere in the unconditional proofs. -/
theorem bound213_of_gap (gap : ∀ W : Bag, ¬ Rare206 W)
    (P Q : Bag) (hp : Primes P) (hq : Primes Q) (h3 : P.card = 3 ∨ Q.card = 3)
    (e : mass P * mass Q = 1) : 213 ≤ (P ∪ Q).card := by
  by_contra! h
  rcases h3 with h3|h3
  · obtain ⟨_,_,_,_,_,_,_,hr⟩ := huge_pair hp hq h3 e (by omega)
    exact gap _ hr
  · rw [union_comm] at h
    obtain ⟨_,_,_,_,_,_,_,hr⟩ := huge_pair hq hp h3 (by rw [mul_comm,e]) (by omega)
    exact gap _ hr

end E307
#print axioms E307.huge_pair
#print axioms E307.bound213_of_gap

/-! A cardinality-preserving comparison. The sharp form below is equivalent
    to S(W) ≤ S(first 58) + D(first 58)/D(W) when |W|=59. -/
namespace E307
open Finset
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1600000

theorem spend {A : Bag} {f c : ℕ → ℚ} {n : ℕ}
    (hf : ∀ p ∈ A, 0 ≤ f p) (hc : ∀ p ∈ A, 0 ≤ c p)
    (h : ∀ p ∈ A, c p ≤ 1 → f p * (1 - c p)^n ≤ 1) (hcap : ∑ p ∈ A, c p ≤ 1) :
    (∏ p ∈ A, f p) * (1 - ∑ p ∈ A, c p)^n ≤ 1 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hp' : p ∈ insert p S := mem_insert_self _ _
    have hc' : ∀ q ∈ S, 0 ≤ c q := fun q hq => hc q (mem_insert_of_mem hq)
    have hf' : ∀ q ∈ S, 0 ≤ f q := fun q hq => hf q (mem_insert_of_mem hq)
    rw [sum_insert hp] at hcap
    have ha := hc p hp'
    have hb : 0 ≤ ∑ q ∈ S, c q := sum_nonneg hc'
    have hS := ih hf' hc' (fun q hq => h q (mem_insert_of_mem hq)) (by linarith)
    have h0 : 0 ≤ (∏ q ∈ S, f q) := prod_nonneg hf'
    have h1 : 1 - (c p + ∑ q ∈ S, c q) ≤ (1 - c p)*(1 - ∑ q ∈ S, c q) := by
      linarith only [mul_nonneg ha hb]
    rw [prod_insert hp, sum_insert hp]
    calc
      _ ≤ f p * (∏ q ∈ S, f q) * ((1-c p)*(1-∑ q ∈ S, c q))^n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h1 n) (mul_nonneg (hf p hp') h0)
      _ = (f p*(1-c p)^n) * ((∏ q ∈ S, f q)*(1-∑ q ∈ S, c q)^n) := by rw [mul_pow]; ring
      _ ≤ 1 := mul_le_one₀ (h p hp' (by linarith)) (mul_nonneg h0 (pow_nonneg (by linarith) n)) hS

theorem combine_cost {a b h k : ℚ} {n : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (h0 : h+k ≤ 1) (h1 : a*(1-h)^n ≤ 1) (h2 : b*(1-k)^n ≤ 1) :
    a*b*(1-(h+k))^n ≤ 1 := by
  have ht : 1-(h+k) ≤ (1-h)*(1-k) := by linarith only [mul_nonneg hh hk]
  calc
    _ ≤ a*b*((1-h)*(1-k))^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) ht n) (mul_nonneg ha hb)
    _ = (a*(1-h)^n)*(b*(1-k)^n) := by rw [mul_pow]; ring
    _ ≤ 1 := mul_le_one₀ h1 (mul_nonneg hb (pow_nonneg (by linarith) n)) h2

theorem weight59 {W : Bag} (hw : Primes W) (hc : W.card = 59)
    {r : ℚ} (hr : 0 ≤ r) {n : ℕ} (hcap : r*(mass L59 - mass W) ≤ 1)
    (hmiss : ∀ p ∈ L59 \ W, r*(1/(p : ℚ)-1/277) ≤ 1 → (277/(p : ℚ))*(1-r*(1/(p : ℚ)-1/277))^n ≤ 1)
    (hextra : ∀ q ∈ W \ L59, r*(1/277-1/(q : ℚ)) ≤ 1 → ((q : ℚ)/277)*(1-r*(1/277-1/(q : ℚ)))^n ≤ 1) :
    (D W : ℚ) * (1-r*(mass L59 - mass W))^n ≤ D L59 := by
  let H := L59 \ W
  let X := W \ L59
  let a (p : ℕ) := (277 : ℚ) / p
  let b (q : ℕ) := (q : ℚ) / 277
  let ch (p : ℕ) := r*(1/(p : ℚ)-1/277)
  let cx (q : ℕ) := r*(1/277-1/(q : ℚ))
  have hh : ∀ p ∈ H, 0 ≤ ch p := by
    intro p hp
    obtain ⟨hp0,hp1⟩ := fits (lo := 2) (hi := 278) (mem_sdiff.mp hp).1
    apply mul_nonneg hr
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by exact_mod_cast (show 0 < p by omega))
      (by exact_mod_cast (show p ≤ 277 by omega)))
  have hx : ∀ q ∈ X, 0 ≤ cx q := by
    intro q hq
    obtain ⟨hq0,hq1⟩ := mem_sdiff.mp hq
    have h : 278 ≤ q := le_of_not_gt (fun h => hq1 (covers (hw q hq0) (hw q hq0).two_le h))
    exact mul_nonneg hr (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (show 277 ≤ q by omega))))
  have hea : H.card = X.card := by
    have h1 := card_sdiff_add_card_inter L59 W
    have h2 := card_sdiff_add_card_inter W L59
    rw [inter_comm, facts59.1] at h1
    rw [hc] at h2
    exact Nat.add_right_cancel (h1.trans h2.symm)
  have he : (∑ p ∈ H, ch p) + (∑ q ∈ X, cx q) = r*(mass L59-mass W) := by
    unfold ch cx
    rw [← mul_sum,← mul_sum,sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,hea]
    have h1 : mass H + mass (W ∩ L59) = mass L59 := by
      rw [inter_comm]
      exact partsMass L59 W
    have h2 : mass X + mass (W ∩ L59) = mass W := partsMass W L59
    unfold mass at *
    rw [← h1,← h2]
    ring
  have hs := he.trans_le hcap
  have hsa := sum_nonneg hh
  have hsb := sum_nonneg hx
  have ha : ∀ p ∈ H, 0 ≤ a p := by intro p _; unfold a; positivity
  have hb : ∀ p ∈ X, 0 ≤ b p := by intro p _; unfold b; positivity
  have hh' := spend (n := n) ha hh hmiss (by linarith)
  have hx' := spend (n := n) hb hx hextra (by linarith)
  have h := combine_cost (prod_nonneg ha) (prod_nonneg hb) hsa hsb hs hh' hx'
  rw [he] at h
  have ec : (∏ p ∈ H, a p) * (∏ q ∈ X, b q) * (D L59 : ℚ) = D W := by
    have h1 : D H * D (W ∩ L59) = D L59 := by
      rw [inter_comm]
      exact partsD L59 W
    have h2 : D X * D (W ∩ L59) = D W := partsD W L59
    have hD : (0 : ℚ) < D H := by
      exact_mod_cast (show 0 < D H from prod_pos (fun p hp =>
        lt_of_lt_of_le (by decide : 0 < 2) (fits (lo := 2) (hi := 278) (mem_sdiff.mp hp).1).1))
    have ea : (∏ p ∈ H, a p) = 277^H.card / (D H : ℚ) := by
      simp only [a, prod_div_distrib, prod_const,D,Nat.cast_prod]
    have eb : (∏ q ∈ X, b q) = (D X : ℚ) / 277^X.card := by
      simp only [b, prod_div_distrib, prod_const,D,Nat.cast_prod]
    rw [ea,eb,hea,← h1,← h2,Nat.cast_mul,Nat.cast_mul]
    field_simp
  have hh0 := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℚ) (D L59))
  rw [one_mul, mul_right_comm _ _ (D L59 : ℚ), ec] at hh0
  exact hh0

theorem sharp59 {W : Bag} (hw : Primes W) (hc : W.card = 59)
    (hm : 277*(mass L59 - mass W) ≤ 1) :
    (D W : ℚ)*(1-277*(mass L59 - mass W)) ≤ D L59 := by
  rw [← pow_one (1-277*(mass L59 - mass W))]
  apply weight59 hw hc (by norm_num) hm
  · intro p hp _
    have h : (0 : ℚ) < p := by
      exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (fits (lo := 2) (hi := 278) (mem_sdiff.mp hp).1).1)
    rw [pow_one]
    field_simp
    linarith only [sq_nonneg ((p : ℚ)-277)]
  · intro q hq _
    have h : (0 : ℚ) < q := by exact_mod_cast (hw q (mem_sdiff.mp hq).1).pos
    rw [pow_one]
    field_simp
    linarith


theorem spend64 {f c : ℚ} (hc : 0 ≤ c) (hc' : c ≤ 1) (hf : f ≤ 1 + 64*c) :
    f*(1-c)^64 ≤ 1 := by
  have hh : f ≤ (1+c)^64 := by
    have h := one_add_mul_le_pow (show -2 ≤ c by linarith) 64
    norm_num only [Nat.cast_ofNat] at h
    exact hf.trans h
  calc
    _ ≤ (1+c)^64*(1-c)^64 := mul_le_mul_of_nonneg_right hh (pow_nonneg (by linarith) _)
    _ = ((1+c)*(1-c))^64 := (mul_pow _ _ _).symm
    _ ≤ 1 := pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by linarith [sq_nonneg c])

theorem small59 {W : Bag} (hw : Primes W) (hc : W.card = 59)
    (hmax : ∀ p ∈ W, p ≤ 2000) (hs : 2-2/277 ≤ mass W) : D W ≤ 10^124 := by
  have h0 : 11/16 ≤ 1 - (2000/64)*(mass L59 - mass W) := by linarith only [hs,facts59.2.2]
  have h := weight59 hw hc (r := 2000/64) (n := 64) (by norm_num) (by linarith) (by
    intro p hp hin
    obtain ⟨hp0,hp1⟩ := fits (lo := 2) (hi := 278) (mem_sdiff.mp hp).1
    have hpos : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
    have hb : (p : ℚ) ≤ 277 := by exact_mod_cast (show p ≤ 277 by omega)
    apply spend64 (mul_nonneg (by norm_num)
      (sub_nonneg.mpr (one_div_le_one_div_of_le hpos hb))) hin
    field_simp
    linarith) (by
    intro q hq hin
    obtain ⟨hq0,hq1⟩ := mem_sdiff.mp hq
    have ht : 278 ≤ q := le_of_not_gt (fun h => hq1 (covers (hw q hq0) (hw q hq0).two_le h))
    have hpos : (0 : ℚ) < q := by exact_mod_cast (hw q hq0).pos
    have hl : 277 ≤ (q : ℚ) := by exact_mod_cast (show 277 ≤ q by omega)
    have hu : (q : ℚ) ≤ 2000 := by exact_mod_cast hmax q hq0
    apply spend64 (mul_nonneg (by norm_num)
      (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hl))) hin
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)])
  have h' := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h0 64) (posD' hw).le).trans h
  have hd : (D L59 : ℚ) < 878*10^110 := by exact_mod_cast facts59.2.1
  exact_mod_cast (show (D W : ℚ) ≤ 10^124 by linarith only [h',hd])

theorem core59_bounds {W : Bag} {u : ℕ} (hw : Primes W) (hc : W.card = 59)
    (hmax : ∀ p ∈ W, p ≤ u) (hs : 2-2/(u : ℚ) ≤ mass W) :
    D W ≤ 10^124 ∧ (10^6 ≤ u → D W ≤ 253 * 10^111) := by
  rw [show (2 : ℚ)/u = 2*(1/(u : ℚ)) by ring] at hs
  have hd : (D L59 : ℚ) < 878*10^110 := by exact_mod_cast facts59.2.1
  constructor
  · by_cases hu : u < 277
    · have hsub : W ⊆ L59 := fun p hp => covers (hw p hp) (hw p hp).two_le
        (show p < 278 from (hmax p hp).trans_lt (by omega))
      have he : W = L59 := eq_of_subset_of_card_le hsub (by rw [hc, facts59.1])
      rw [he]
      exact facts59.2.1.le.trans (by decide +kernel)
    by_cases ht : u ≤ 2000
    · have h : 1/(u : ℚ) ≤ 1/277 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 277 ≤ u by omega))
      exact small59 hw hc (fun p hp => (hmax p hp).trans ht) (by linarith only [h,hs])
    have h : 1/(u : ℚ) ≤ 1/2000 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 2000 ≤ u by omega))
    have h0 : 1/20 ≤ 1-277*(mass L59 - mass W) := by linarith only [h,hs,facts59.2.2]
    have h1 := (mul_le_mul_of_nonneg_left h0 (posD' hw).le).trans (sharp59 hw hc (by linarith))
    exact_mod_cast (show (D W : ℚ) ≤ 10^124 by linarith only [h1,hd])
  · intro hu
    have h : 1/(u : ℚ) ≤ 1/10^6 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hu)
    have h0 : 348/1000 ≤ 1-277*(mass L59 - mass W) := by linarith only [h,hs,facts59.2.2]
    have h1 := (mul_le_mul_of_nonneg_left h0 (posD' hw).le).trans (sharp59 hw hc (by linarith))
    exact_mod_cast (show (D W : ℚ) ≤ 253*10^111 by linarith only [h1,hd])

end E307

/-! A finite height for the entire 61-prime level, without enumeration. -/
namespace E307
open Finset
set_option exponentiation.threshold 4096
set_option maxHeartbeats 2000000

theorem det_height {W : Bag} {u : ℕ} (hw : Primes W) (h : NearSplit W u) :
    5*u ≤ 12 * D W := by
  obtain ⟨G,H,hw',hd,_,hpos,hcap,_⟩ := h
  have hg : Primes G := hw.sub (by rw [← hw']; exact subset_union_left)
  have hh : Primes H := hw.sub (by rw [← hw']; exact subset_union_right)
  have hp : D W = D G * D H := by rw [← hw']; exact prod_union hd
  have hn : (D W : ℚ) * (mass G * mass H) = ((N G * N H : ℕ) : ℚ) := by
    rw [hp,Nat.cast_mul,Nat.cast_mul,← ratio hg,← ratio hh]
    ring
  have he : (D W : ℚ) * (1 - mass G * mass H) = (D W : ℚ) - ((N G * N H : ℕ) : ℚ) := by
    rw [mul_sub,mul_one,hn]
  have h1 : 1 ≤ (D W : ℚ) * (1 - mass G * mass H) := by
    have hz := mul_pos (posD' hw) hpos
    rw [he] at hz ⊢
    have hlt : N G * N H < D W := by exact_mod_cast (sub_pos.mp hz)
    have hu : ((N G * N H : ℕ) : ℚ) + 1 ≤ (D W : ℚ) := by
      exact_mod_cast Nat.succ_le_of_lt hlt
    linarith
  have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℚ) u)
  have h3 := mul_le_mul_of_nonneg_left hcap (posD' hw).le
  exact_mod_cast (show 5*(u : ℚ) ≤ 12 * D W by linarith only [h2,h3])

theorem minprod4 {A : Bag} (ha : Primes A) (hc : 4 ≤ A.card) : 210 ≤ D A := by
  let R := pool 2 8
  have hr : R.card = 4 ∧ D R = 210 := by decide +kernel
  have hv : (R \ A).card ≤ (A \ R).card := by
    have h := card_sdiff_add_card_inter R A
    have h' := card_sdiff_add_card_inter A R
    rw [inter_comm,hr.1] at h
    omega
  have h1 : D (R \ A) ≤ 7^(R \ A).card := by
    apply prod_le_pow_card
    intro p hp
    have h := (fits (lo := 2) (hi := 8) (mem_sdiff.mp hp).1).2
    omega
  have h2 : 7^(A \ R).card ≤ D (A \ R) := by
    apply pow_card_le_prod
    intro p hp
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hp
    exact le_of_not_gt (fun h => hn (covers (ha p hm) (ha p hm).two_le (by omega)))
  have h3 := h1.trans ((Nat.pow_le_pow_right (by decide : 0 < 7) hv).trans h2)
  rw [← hr.2,← partsD R A,← partsD A R,inter_comm]
  exact Nat.mul_le_mul_right _ h3

theorem tail_side61 {P Q : Bag} {v : ℕ} (hp : Primes P) (hq : Primes Q)
    (e : mass P * mass Q = 1) (hc : (P ∪ Q).card = 61)
    (hv : v ∈ P) (hb : 1000 ≤ v) :
    210 ≤ D (P.erase v) ∧ 5 * D P ≤ 6 * D Q := by
  have ha : Primes (P ∪ Q) := fun p hm => (mem_union.mp hm).elim (hp p) (hq p)
  have hu := small66 ha (by omega)
  rw [show mass (P ∪ Q) = mass P + mass Q from sum_union (separated hp hq e)] at hu
  have hl := reciprocal_gap (u := 84/100) e (mass_nonneg P) hu.le (by norm_num) (by norm_num)
  constructor
  · have hg := hp.sub (erase_subset v P)
    apply minprod4 hg
    by_contra! hh
    have h3 : (P.erase v).card ≤ 2 := by
      have h4 : P.card ≠ 4 := by
        intro h4
        have := four_force_68 P Q hp hq h4 e
        omega
      have := card_erase_add_one hv
      omega
    have h : mass (P.erase v) ≤ 5/6 := by
      have h0 := cut (lo := 2) (hi := 5) (by decide) (by decide) hg (fun p h => (hg p h).two_le)
      have hr : (pool 2 5).card = 2 ∧ mass (pool 2 5) = 5/6 := by decide +kernel
      rw [hr.1,hr.2] at h0
      push_cast at h0
      have h3' : ((P.erase v).card : ℚ) ≤ 2 := by exact_mod_cast h3
      linarith only [h0,h3']
    have h1 : 1/(v : ℚ) ≤ 1/1000 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hb)
    linarith only [h, h1, hl, splitMass hv]
  · have h : (D P : ℚ) * mass P = D Q := by rw [ratio hp, exchange hp hq e]
    have h' := mul_le_mul_of_nonneg_left hl.le (posD' hp).le
    exact_mod_cast (show 5 * (D P : ℚ) ≤ 6 * D Q by linarith only [h,h',posD' hp])

theorem side_bound61 {P Q : Bag} {v : ℕ} (hp : Primes P) (hq : Primes Q)
    (e : mass P * mass Q = 1) (hc : (P ∪ Q).card = 61)
    (hv : v ∈ P) (hb : 1000 ≤ v) :
    (5 * 210^2) * D (P ∪ Q) ≤ 6 * (D ((P ∪ Q).erase v))^2 := by
  obtain ⟨h1,h2⟩ := tail_side61 hp hq e hc hv hb
  have hd := separated hp hq e
  have he : (P ∪ Q).erase v = P.erase v ∪ Q := by
    have hnv := disjoint_left.mp hd hv
    ext p
    simp only [mem_erase,mem_union]
    by_cases h : p = v
    · subst p; simp [hnv]
    · simp [h]
  have hd' : D (P.erase v ∪ Q) = D (P.erase v) * D Q := prod_union (hd.mono_left (erase_subset _ _))
  rw [he,hd',show D (P ∪ Q) = D P * D Q from prod_union hd]
  calc
    _ = 210^2 * D Q * (5 * D P) := by ring
    _ ≤ (D (P.erase v))^2 * D Q * (6 * D Q) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 2)) h2
    _ = _ := by ring

theorem both_sides61 {P Q : Bag} {v : ℕ} (hp : Primes P) (hq : Primes Q)
    (e : mass P * mass Q = 1) (hc : (P ∪ Q).card = 61)
    (hv : v ∈ P ∪ Q) (hb : 1000 ≤ v) :
    (5 * 210^2) * D (P ∪ Q) ≤ 6 * (D ((P ∪ Q).erase v))^2 := by
  rcases mem_union.mp hv with h | h
  · exact side_bound61 hp hq e hc h hb
  · rw [union_comm]
    exact side_bound61 hq hp (by rw [mul_comm,e]) (by rw [union_comm,hc]) h hb


theorem prepare61 {P Q : Bag} (hp : Primes P) (hq : Primes Q)
    (e : mass P * mass Q = 1) (hc : (P ∪ Q).card = 61) :
    ∃ W : Bag, ∃ u v : ℕ, u < v ∧ 0 < u ∧ u ∉ W ∧ v ∉ W ∧
      P ∪ Q = insert u (insert v W) ∧ W.card = 59 ∧ (∀ p ∈ W, p < u) ∧
      5*u ≤ 12 * D W ∧ D W ≤ 10^124 ∧ (10^6 ≤ u → D W ≤ 253 * 10^111) ∧
      (D (P ∪ Q) < 10^183 ∨ (5 * 210^2) * D (P ∪ Q) ≤ 6 * (D W * u)^2) := by
  let U := P ∪ Q
  have ha : Primes U := fun p hm => (mem_union.mp hm).elim (hp p) (hq p)
  have hu : U.card = 61 := hc
  obtain ⟨v,hv,hm⟩ := exists_max_image U (fun x => x) (card_pos.mp (by omega))
  have hc1 : (U.erase v).card = 60 := by rw [card_erase_of_mem hv,hu]
  obtain ⟨u,hu',hm'⟩ := exists_max_image (U.erase v) (fun x => x) (card_pos.mp (by omega))
  let W := (U.erase v).erase u
  have hcw : W.card = 59 := by unfold W; rw [card_erase_of_mem hu',hc1]
  have htu := mem_erase.mp hu'
  have hlt : u < v := lt_of_le_of_ne (hm _ htu.2) htu.1
  have hub := (ha _ htu.2).pos
  have hwn : u ∉ W := notMem_erase _ _
  have hvn : v ∉ W := fun h => notMem_erase _ _ (mem_erase.mp h).2
  have hun : P ∪ Q = insert u (insert v W) := by
    rw [insert_comm]
    unfold W
    rw [insert_erase hu',insert_erase hv]
  obtain ⟨hw,hs,hn⟩ := necessary61 hp hq e hwn hvn hlt.ne hun hcw hub le_rfl hlt.le
  obtain ⟨hd,hd'⟩ := core59_bounds hw hcw (fun p h => hm' p (mem_erase.mp h).2) hs
  have hless : ∀ p ∈ W, p < u := fun p h =>
    lt_of_le_of_ne (hm' p (mem_erase.mp h).2) (mem_erase.mp h).1
  refine ⟨W,u,v,hlt,hub,hwn,hvn,hun,hcw,hless,det_height hw hn,hd,hd',?_⟩
  by_cases hb : 1000 ≤ v
  · right
    have he : D W * u = D (U.erase v) := splitD hu'
    rw [he]
    exact both_sides61 hp hq e hc hv hb
  · left
    have hd0 : D U ≤ 999^U.card := by
      apply prod_le_pow_card
      intro p h
      exact (hm p h).trans (show v ≤ 999 by omega)
    change D U < 10^183
    rw [hu] at hd0
    exact hd0.trans_lt (by decide +kernel)

theorem height61_second {P Q : Bag} (hp : Primes P) (hq : Primes Q)
    (e : mass P * mass Q = 1) (hc : (P ∪ Q).card = 61) :
    ∃ W : Bag, ∃ u v : ℕ, u < v ∧ u ∉ W ∧ v ∉ W ∧
      P ∪ Q = insert u (insert v W) ∧ W.card = 59 ∧ (∀ p ∈ W, p < u) ∧
      u < 10^114 ∧ D (P ∪ Q) < 10^450 := by
  obtain ⟨W,u,v,hlt,_,hu,hv,he,hw,hwlt,hb,hd,hd',ht⟩ := prepare61 hp hq e hc
  have hh : u < 10^114 ∧ D W * u ≤ 154 * 10^225 := by
    by_cases h : 10^6 ≤ u
    · have h1 := hd' h
      have h2 : u ≤ 608 * 10^111 := by omega
      exact ⟨h2.trans_lt (by decide +kernel),(Nat.mul_le_mul h1 h2).trans (by decide +kernel)⟩
    · have h1 := le_of_not_ge h
      exact ⟨h1.trans_lt (by decide +kernel),(Nat.mul_le_mul hd h1).trans (by decide +kernel)⟩
  refine ⟨W,u,v,hlt,hu,hv,he,hw,hwlt,hh.1,?_⟩
  rcases ht with ht | ht
  · exact ht.trans (by decide +kernel)
  · have h := ht.trans (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hh.2 2))
    omega

/-- Fully unconditional and symmetric in the sets; no primality or
    numerical bound beyond what is explicit in the question. -/
theorem height61 (P Q : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (hc : (P ∪ Q).card = 61)
    (e : (∑ p ∈ P, 1 / (p : ℚ)) * (∑ q ∈ Q, 1 / (q : ℚ)) = 1) :
    (∏ p ∈ P ∪ Q, p) < 10^450 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h⟩ := height61_second hp hq e hc
  exact h

/-- Sharper bound given (and only given) the external search premise. -/
theorem height263_of_complete_check
    (checked : ∀ W : Bag, W.card = 59 → Primes W → 2-2/(10^20 : ℚ) ≤ mass W →
      ¬ NearSplit W (10^20))
    (P Q : Bag) (hp : Primes P) (hq : Primes Q) (hc : (P ∪ Q).card = 61)
    (e : mass P * mass Q = 1) : D (P ∪ Q) < 10^263 := by
  obtain ⟨W,u,v,hlt,_,hu,hv,he,hw,_,_,hd,hd',ht⟩ := prepare61 hp hq e hc
  have h20 : u < 10^20 := by
    apply second_bound_of_complete_check (10^20) (by decide) _ hp hq e hu hv hlt he hw
    push_cast
    exact checked
  have hh : D W * u ≤ 253 * 10^131 := by
    by_cases h : 10^6 ≤ u
    · exact (Nat.mul_le_mul (hd' h) h20.le).trans (by decide +kernel)
    · exact (Nat.mul_le_mul hd (le_of_not_ge h)).trans (by decide +kernel)
  rcases ht with ht | ht
  · exact ht.trans (by decide +kernel)
  · have h := ht.trans (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hh 2))
    omega

/-- A second, wider and independently enumerated window. -/
theorem height259_of_complete_check
    (checked : ∀ W : Bag, W.card = 59 → Primes W → 2-2/(10^18 : ℚ) ≤ mass W →
      ¬ NearSplit W (10^18))
    (P Q : Bag) (hp : Primes P) (hq : Primes Q) (hc : (P ∪ Q).card = 61)
    (e : mass P * mass Q = 1) : D (P ∪ Q) < 10^259 := by
  obtain ⟨W,u,v,hlt,_,hu,hv,he,hw,_,_,hd,hd',ht⟩ := prepare61 hp hq e hc
  have h18 : u < 10^18 := by
    apply second_bound_of_complete_check (10^18) (by decide) _ hp hq e hu hv hlt he hw
    push_cast
    exact checked
  have hh : D W * u ≤ 253 * 10^129 := by
    by_cases h : 10^6 ≤ u
    · exact (Nat.mul_le_mul (hd' h) h18.le).trans (by decide +kernel)
    · exact (Nat.mul_le_mul hd (le_of_not_ge h)).trans (by decide +kernel)
  rcases ht with ht | ht
  · exact ht.trans (by decide +kernel)
  · have h := ht.trans (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hh 2))
    omega

end E307

#print axioms E307.height61
#print axioms E307.height263_of_complete_check

#print axioms E307.height259_of_complete_check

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

theorem no_small_from_factorial {B R : ℕ} (h : Nat.Coprime R (Nat.factorial B)) :
    ¬∃ p : ℕ, Nat.Prime p ∧ p ∣ R ∧ p ≤ B := by
  rintro ⟨p,hp,hr,hb⟩
  exact hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hr (Nat.dvd_factorial hp.pos hb))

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

/- Independent second obstruction through the other factor. -/
def residualV : ℕ := 2640322258659807142487851842440924287873201779099636291208674039295400393816544843315016750439995621026810461848429113597807971972636863467724258738668846633432200226760164069843278675855588976077440537305921539048679888606606247778834660223218948852702438264822934276692222330673237941916275402523323531597100153895840194498150983716665798119410621781298727064218375767447823936223319578338064180057587824580222300154000640835044117757397299644168109074856999879933536356988190023901270875383344808905737363973780441169885497542027246761959107625182365746208495684624831523362707869325316531071952939409251431860124692404258263027899121086317666228693463498669800949917797812854203700559618188449209701467213626637582360019567680957899829665342888253150191706267068736991423608569225291940655445992643994696651687229777699516058257
def complementV : ℕ := 1901317174024115022948352899522979816657090073487144982339713962095256877527959347378757524022932017630084979115871621188561404851858860900311858181093295773913640814068112070892745403383695639503912204893240623086641241181473805382243052596043833265488271668148265863059059953641866384639957798763295108885750203694300240841143306403587983458023132139837944774519481732981445746451711349667850628584781459729936297499288864980386937778938468448124836657593182839750701909617800766569363103786720822492793078495235200746403973635872217765054411122330189045331411321552924532179983660173984124266020165824779618478707752036316678184236766392145320226693585952179398946593714197284948097342674047177580392978743324304491377276359017389365646649017391804479585083702260054079920934306510432465228746170660709049165987058616326496313311462699129475173835234012164213630002669002891185121509615452831776934618822720812784038248043546765601124646806869068163186818180241946463753850466487468563873596341694062092174987341035961828782648622908148261909114018124029659206676461108034943876816872705500992994314052148900994321883140218670820446645499399691783258115120913932333272592730092429536087872283530743231713334800964106456430880592070653806334170654197927872911351588240200361547887330306665830583096767258435717179821519684419877371210878352199978047877206066430237572388256233936330717853
def requiredV : ℕ := 6183960184827360143058692829159389203457903990388448878770621785481862695718085349751098655680309788627535308109873757353521162922251373637366794329196904836586591633695889271971202296599289608230470733435525560304596811399350928342203866510263479366101931975433362318030078423332805285764086491922204179661224734131115950240648418919370281571179754988506558357278775660583021045564705343999434102330397226415476089256339688127482480978205483085795104203479984072339740394249124503950144197537063356078420501926974021647471855797562157642795470129040116373263851959646191806634799094224503495759179444957764521875466633364442924306833369323403734288856621047331470981234303661964957969721206708834456087268239951914963635171518439274098422411394214498063777401895868095286826509082723725665698046194642882836268914392407

theorem via_sieve (sieve : Nat.Coprime residualV (Nat.factorial 28485204464640))
    (Q : Bag) (hq : Primes Q) (hD : D Q = 5*subject+6)
    (hN : N Q = 6*subject) : False := by
  apply no_small_from_factorial sieve
  apply forced_divisor (R := residualV) (C := complementV) (n := requiredV)
    (k := 61) hq
  · decide +kernel
  · rw [hD]; decide +kernel
  · rw [hN]; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end E307.Index41
#print axioms E307.Index41.identify
#print axioms E307.Index41.no_partner
#print axioms E307.Index41.no_reciprocal_partner
#print axioms E307.Index41.exclude_index41
#print axioms E307.Index41.via_sieve
