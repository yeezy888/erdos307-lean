import Price16

namespace E307.Level16
open Finset
open E307.Level13 (primeUnion amgm cap59 cap60 addN unionN terminal
  loss prod8 penalty err Bracket)
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096
set_option maxRecDepth 4096

def HighWitness (G Q : Bag) : Prop :=
  Primes G ∧ Primes Q ∧ Disjoint G Q ∧ G.card = 14 ∧ Q.card = 45 ∧ 2 ∉ G ∧
  2-1/797-1/10^7 ≤ mass G + mass Q ∧
  94/100 < mass G ∧ mass G < 1062/1000 ∧
  ∀ p ∈ G, ∃ k : ℕ, D Q * p = N Q + k*p^2

theorem high {P Q : Bag} {x z : ℕ} (h : WithMax P Q z)
    (hx : x ∈ P.erase z) (hx' : 797 ≤ x) : HighWitness ((P.erase z).erase x) Q := by
  let G := (P.erase z).erase x
  have hs : G ⊆ P := (erase_subset _ _).trans (erase_subset _ _)
  have hg := h.hp.sub hs
  have hd := Disjoint.mono_left hs h.toStart.disj
  have hc : G.card = 14 := by unfold G; rw [card_erase_of_mem hx,h.block]
  have h2 : 2 ∉ G := fun h2 => h.left (mem_erase.mp h2).2
  have hsum : mass G + 1/(x:ℚ) + 1/(z:ℚ) = mass P := by
    rw [show mass G + 1/(x:ℚ) = _ from splitMass hx,splitMass h.hz]
  have hf := cap59 (primeUnion hg h.hq) (by rw [card_union_of_disjoint hd,hc,h.cq])
  rw [show mass (G ∪ Q) = mass G + mass Q from sum_union hd] at hf
  have hx0 : 1/(x:ℚ) ≤ 1/797 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hx')
  have hu : mass P + mass Q < 2003607/1000000 := by
    linarith only [hf,hx0,h.small,hsum]
  have h1 := mul_le_mul_of_nonneg_left hu.le (mass_nonneg P)
  have hl : 9413/10000 < mass P := by
    by_contra! h0
    nlinarith only [h1,h.eq,h0,sq_nonneg (mass P - 9413/10000)]
  have hr : mass P < 1062/1000 := by
    by_contra! h0
    nlinarith only [h1,h.eq,h0,sq_nonneg (mass P - 1062/1000)]
  refine ⟨hg,h.hq,hd,hc,h.cq,h2,?_,?_,?_,?_⟩
  · change _ ≤ mass G + _
    linarith only [h.toStart.lb,hsum,hx0,h.small]
  · change _ < mass G
    linarith only [hl,hsum,hx0,h.small]
  · change mass G < _
    have u : 0 ≤ 1/(x:ℚ) := by positivity
    have v : 0 ≤ 1/(z:ℚ) := by positivity
    linarith only [hr,hsum,u,v]
  · intro p hp
    have hp' := hs hp
    refine ⟨N (P.erase p),?_⟩
    have e := exchange h.hq h.hp ((mul_comm _ _).trans h.eq)
    rw [exchange h.hp h.hq h.eq,addN h.hp hp',← e,← splitD hp']
    ring

structure Low (P Q : Bag) (z : ℕ) : Prop extends WithMax P Q z where
  cut : ∀ p ∈ P.erase z, p < 797

variable {P Q : Bag} {z : ℕ}

theorem Low.both (h : Low P Q z) :
    3 * (D (P.erase z):ℚ) < 2 * 2^92 ∧ (2:ℚ)^383 < D (P.erase z) * (D Q:ℚ) := by
  have hg := h.hp.sub (erase_subset z P)
  have hd := Disjoint.mono_left (erase_subset z P) h.toStart.disj
  have hc : (P.erase z ∪ Q).card = 60 := by rw [card_union_of_disjoint hd,h.toWithMax.block,h.cq]
  have hf := primeUnion hg h.hq
  have h1 := big60 hf hc (fun p hp => (hf p hp).two_le)
  rw [show D (P.erase z ∪ Q) = D (P.erase z) * D Q from prod_union hd] at h1
  exact ⟨by exact_mod_cast product h.toWithMax h.cut,by exact_mod_cast h1⟩

theorem Low.gap (h : Low P Q z) :
    let G := P.erase z
    0 < mass G ∧ 0 < err G Q ∧ err G Q < 1/2^200 ∧
    mass Q + err G Q = 1 / mass G := by
  let G := P.erase z
  have hg : Primes G := h.hp.sub (erase_subset _ _)
  have hl : 925/1000 < mass G := h.toWithMax.massBounds.1
  have h0 : 0 < mass G := by linarith
  have hd := posD' hg
  have hq := posD' h.hq
  have hc : (2:ℚ)^383 < D G * (D Q:ℚ) := h.both.2
  have ha : 3*(D G : ℚ) < 2 * 2^92 := h.both.1
  have hr : (D G:ℚ)^2 * 2^200 < (D G:ℚ) * D Q * mass G := by
    have h1 := mul_self_le_mul_self (by positivity) ha.le
    have h2 := mul_lt_mul_of_pos_left hl (mul_pos hd hq)
    nlinarith only [h1,h2,hc]
  have hb : (D G:ℚ) / mass G / D Q < 1 / 2^200 := by
    rw [div_lt_iff₀ hq,div_lt_iff₀ h0]
    apply lt_of_mul_lt_mul_left _ hd.le
    nlinarith only [hr]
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
  Primes F ∧ F.card = 60 ∧ (∀ p ∈ F, p ≤ 1000000) ∧ 2 < mass F ∧
    ∃ m n : ℕ, 0 < m ∧ m < n ∧ n < 2^92 ∧
      (m ∣ D F ∨ n ∣ D F) ∧ ∃ δ : ℚ, 0 < δ ∧ δ < 1 / 2^200 ∧
        mass F + δ = (n:ℚ)/m + (m:ℚ)/n

theorem Low.approx (h : Low P Q z) (hq : ∀ p ∈ Q, p ≤ 1000000) :
    Approx60 (P.erase z ∪ Q) := by
  let G := P.erase z
  have hg : Primes G := h.hp.sub (erase_subset _ _)
  have hd := Disjoint.mono_left (erase_subset z P) h.toStart.disj
  have hc : (G ∪ Q).card = 60 := by rw [card_union_of_disjoint hd,h.toWithMax.block,h.cq]
  have hf : ∀ p ∈ G ∪ Q, p ≤ 1000000 := by
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact le_trans (h.cut p hp).le (by decide)
    · exact hq p hp
  obtain ⟨h0,he,he',hf'⟩ := h.gap
  have hd0 : 0 < D G := posD hg
  have hu : mass G < 1081/1000 := h.toWithMax.massBounds.2
  have hm : D G < 2^92 := by
    exact_mod_cast (show (D G:ℚ) < 2^92 by linarith only [h.both.1])
  have hn : 0 < N G := by
    have v := mul_pos (posD' hg) h0
    rw [ratio hg] at v
    exact_mod_cast v
  have hn' : N G < 2^92 := by
    have hd' : 3*(D G:ℚ) < 2 * 2^92 := h.both.1
    have hh : (N G:ℚ) < 2^92 := by
      rw [← ratio hg]
      linarith only [hd',mul_lt_mul_of_pos_left hu (posD' hg)]
    exact_mod_cast hh
  have hn0 : D G ≠ N G := by
    intro ht
    have h1 : D G = 1 := by
      have hs := reduced hg
      rw [← ht] at hs
      simpa [Nat.Coprime] using hs
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < G.card by rw [h.toWithMax.block]; decide)
    exact (hg p hp).not_dvd_one (h1 ▸ (dvdD hp : p ∣ D G))
  have hmass : mass G = (N G:ℚ) / D G := by
    rw [eq_div_iff (posD' hg).ne',mul_comm,ratio hg]
  have htotal : mass (G ∪ Q) + err G Q = (N G:ℚ)/D G + (D G:ℚ)/N G := by
    rw [show mass (G ∪ Q) = mass G + mass Q from sum_union hd,add_assoc,hf',
      hmass,one_div,inv_div]
  have hdiv : D G ∣ D (G ∪ Q) := ⟨D Q,prod_union hd⟩
  have hi : ∃ m n : ℕ, 0 < m ∧ m < n ∧ n < 2^92 ∧ (m ∣ D (G ∪ Q) ∨ n ∣ D (G ∪ Q)) ∧
      mass (G ∪ Q) + err G Q = (n:ℚ)/m+(m:ℚ)/n := by
    rcases lt_or_gt_of_ne hn0 with h1|h1
    · exact ⟨_,_,hd0,h1,hn',Or.inl hdiv,htotal⟩
    · exact ⟨_,_,hn,h1,by omega,Or.inr hdiv,htotal.trans (add_comm _ _)⟩
  obtain ⟨m,n,hm0,hmn,hmax,hdiv',ht⟩ := hi
  refine ⟨primeUnion hg h.hq,hc,hf,?_,m,n,hm0,hmn,hmax,hdiv',_,he,he',ht⟩
  have h1 : (m:ℚ)+1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hmn)
  have h2 : (m:ℚ)*n < 2^184 := by
    exact_mod_cast (show m*n < 2^184 by
      have h2 := Nat.mul_lt_mul_of_lt_of_lt (hmn.trans hmax) hmax
      norm_num at h2 ⊢
      exact h2)
  have h3 : 0 < (m:ℚ) := by exact_mod_cast hm0
  have h4 : 0 < (n:ℚ) := by linarith only [h1,h3]
  have hh : (2:ℚ)+1/2^184 ≤ (n:ℚ)/m+(m:ℚ)/n := by
    field_simp
    nlinarith only [sq_nonneg ((n:ℚ)-m-1),h1,h2]
  change 2 < mass (G ∪ Q)
  change err G Q < _ at he'
  linarith only [hh,ht,he']

def FarWitness (G R : Bag) : Prop :=
  Primes G ∧ Primes R ∧ Disjoint G R ∧ G.card = 15 ∧ R.card = 44 ∧ 2 ∉ G ∧
  ∃ t : ℕ, 1000000 < t ∧ ∃ δ : ℚ, 0 < δ ∧ δ < 1/2^200 ∧
    mass G + 1/mass G = mass (G ∪ R) + 1/(t:ℚ) + δ ∧
    D G ^ 4 + D G * N G * D (G ∪ R) +
        t * D G * N G * N (G ∪ R) =
      t * (D G ^ 2 + N G ^ 2) * D (G ∪ R)

theorem Low.far {P Q : Bag} {z t : ℕ} (h : Low P Q z)
    (ht : t ∈ Q) (ht' : 1000000 < t) : FarWitness (P.erase z) (Q.erase t) := by
  let G := P.erase z
  let R := Q.erase t
  have hg : Primes G := h.hp.sub (erase_subset _ _)
  have hr : Primes R := h.hq.sub (erase_subset _ _)
  have hd : Disjoint G R := h.toStart.disj.mono (erase_subset _ _) (erase_subset _ _)
  have hc : R.card = 44 := by unfold R; rw [card_erase_of_mem ht,h.cq]
  obtain ⟨_,he,he',hf⟩ := h.gap
  refine ⟨hg,hr,hd,h.toWithMax.block,hc,h.toWithMax.left,t,ht',_,he,he',?_,?_⟩
  · rw [show mass (G ∪ R) = mass G + mass R from sum_union hd,← hf]
    have h0 : mass R + 1/(t:ℚ) = mass Q := splitMass ht
    change mass G + (mass Q + err G Q) = mass G + mass R + 1/(t:ℚ) + err G Q
    rw [add_assoc (mass G) (mass R),h0,add_assoc]
  · have h1 : D R*t = N G*z + D G :=
      (splitD ht).trans ((exchange h.hp h.hq h.eq).trans (addN h.hp h.hz))
    have h2 : D G*z = N R*t + D R :=
      (splitD h.hz).trans ((exchange h.hq h.hp ((mul_comm _ _).trans h.eq)).trans (addN h.hq ht))
    rw [unionN hg hr hd, show D (G ∪ R) = D G * D R from prod_union hd]
    exact terminal h1 h2

theorem reduce (P Q : Bag) (hp : Primes P) (hq : Primes Q)
    (cp : P.card = 16) (cq : Q.card = 45) (e : mass P * mass Q = 1) :
    (∃ G R, HighWitness G R) ∨ (∃ F, Approx60 F) ∨ (∃ G R, FarWitness G R) := by
  have hn : P.Nonempty := card_pos.mp (by omega)
  let z := P.max' hn
  have hz : WithMax P Q z := ⟨⟨hp,hq,cp,cq,e⟩, max'_mem _ _, fun p h => le_max' _ p h⟩
  by_cases hu : ∀ p ∈ P.erase z, p < 797
  · have h : Low P Q z := ⟨hz,hu⟩
    by_cases hv : ∀ p ∈ Q, p ≤ 1000000
    · exact Or.inr (Or.inl ⟨_,h.approx hv⟩)
    · push Not at hv
      obtain ⟨t,ht,ht'⟩ := hv
      exact Or.inr (Or.inr ⟨_,_,h.far ht ht'⟩)
  · push Not at hu
    obtain ⟨x,hx,hx'⟩ := hu
    exact Or.inl ⟨_,_,high hz hx hx'⟩

theorem not16_45_of_checks
    (c₁ : ∀ G Q, ¬HighWitness G Q)
    (c₂ : ∀ F, ¬Approx60 F)
    (c₃ : ∀ G R, ¬FarWitness G R)
    (P Q : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (cp : P.card = 16) (cq : Q.card = 45) :
    (∑ p ∈ P, 1/(p:ℚ)) * (∑ q ∈ Q, 1/(q:ℚ)) ≠ 1 := by
  intro e
  rcases reduce P Q hp hq cp cq e with ⟨G,R,h⟩ | ⟨F,h⟩ | ⟨G,R,h⟩
  · exact c₁ G R h
  · exact c₂ F h
  · exact c₃ G R h

#print axioms reduce
#print axioms not16_45_of_checks

end E307.Level16

