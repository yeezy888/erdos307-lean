import Sum

/-! Return from the Vieta descent to the original question on prime sets. -/
namespace E307.SumCase
open Finset
set_option maxHeartbeats 1500000

theorem addN {S : Bag} {r : ℕ} (hs : Primes S) (hr : r ∈ S) :
    N S = N (S.erase r) * r + D (S.erase r) := by
  have h0 : (0 : ℚ) < r := by exact_mod_cast (hs r hr).pos
  have h : (N S : ℚ) = N (S.erase r)*(r : ℚ) + D (S.erase r) := by
    rw [← ratio hs, ← ratio (hs.sub (erase_subset r S)), ← splitMass hr, ← splitD hr]
    push_cast
    field_simp
  exact_mod_cast h


variable {P Q : Bag} {p q : ℕ}

theorem cofactor (hp : Primes P) (h : p ∈ P) : (D (P.erase p)).Coprime p := by
  apply Nat.coprime_prod_left_iff.mpr
  intro r hr
  exact (Nat.coprime_primes (hp r (mem_erase.mp hr).2) (hp p h)).mpr (mem_erase.mp hr).1

theorem cross (hp : Primes P) (hq : Primes Q) (e : mass P * mass Q = 1)
    (h : p ∈ P) (k : q ∈ Q) :
    p * N (P.erase p) + D (P.erase p) = D (Q.erase q) * q := by
  rw [mul_comm p,←addN hp h,splitD k,exchange hp hq e]

theorem nontrivial (hp : Primes P) (hq : Primes Q) (e : mass P * mass Q = 1)
    (h : p ∈ P) (k : q ∈ Q) : 0 < N (P.erase p) := by
  by_contra! h0
  have he : D (P.erase p) = D Q := by
    have hm := cross hp hq e h k
    simpa only [splitD k, show N (P.erase p)=0 by omega,mul_zero,zero_add] using hm
  have ht := dvdD k
  rw [←he] at ht
  have hd : q.Coprime (D (P.erase p)) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    have hr' := (mem_erase.mp hr).2
    exact (Nat.coprime_primes (hq q k) (hp r hr')).mpr
      (by rintro rfl; exact disjoint_left.mp (separated hp hq e) hr' k)
  exact (hq q k).coprime_iff_not_dvd.mp hd ht

def Hit (P Q : Bag) (p q : ℕ) : Prop :=
  p ∈ P ∧ q ∈ Q ∧ D (P.erase p) * D (Q.erase q) ∣ p+q

theorem rule (hp : Primes P) (hq : Primes Q) (e : mass P * mass Q = 1)
    (hit : Hit P Q p q) :
    let G := P.erase p
    let H := Q.erase q
    1 + N G*N H = D G*D H ∧ p=D H^2+D G*N H ∧ q=D G^2+D H*N G ∧
      (D G=N G+D H ∨ D H=N H+D G) := by
  obtain ⟨h,k,hk⟩ := hit
  have hg := hp.sub (erase_subset p P)
  have hh := hq.sub (erase_subset q Q)
  have hc : (D (P.erase p)).Coprime (D (Q.erase q)) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro i hi
    apply Nat.coprime_prod_right_iff.mpr
    intro j hj
    exact (Nat.coprime_primes (hg i hi) (hh j hj)).mpr (by
      rintro rfl
      exact disjoint_left.mp (separated hp hq e) (mem_erase.mp hi).2 (mem_erase.mp hj).2)
  exact algebra (posD hg) (posD hh) (hp p h).pos hc (cofactor hp h) (cofactor hq k)
    (cross hp hq e h k) (cross hq hp ((mul_comm _ _).trans e) k h) hk

theorem topTwo (hp : Primes P) (hq : Primes Q) (e : mass P * mass Q = 1)
    (hit : Hit P Q p q) :
    ∀ x ∈ P.erase p ∪ Q.erase q, x < p ∧ x < q := by
  have hp' := posD (hp.sub (erase_subset p P))
  have hq' := posD (hq.sub (erase_subset q Q))
  have ha := nontrivial hp hq e hit.1 hit.2.1
  have hb := nontrivial hq hp ((mul_comm _ _).trans e) hit.2.1 hit.1
  obtain ⟨_,h,k,_⟩ := rule hp hq e hit
  have h1 := Nat.mul_le_mul_left (D (P.erase p)) (show 1 ≤ N (Q.erase q) from hb)
  have h2 := Nat.mul_le_mul_left (D (Q.erase q)) (show 1 ≤ N (P.erase p) from ha)
  have h3 : D (P.erase p) ≤ D (P.erase p)^2 := by nlinarith
  have h4 : D (Q.erase q) ≤ D (Q.erase q)^2 := by nlinarith
  intro x hx
  rcases mem_union.mp hx with hx|hx
  · have := Nat.le_of_dvd hp' (dvdD hx)
    omega
  · have := Nat.le_of_dvd hq' (dvdD hx)
    omega

theorem unique (hp : Primes P) (hq : Primes Q) (e : mass P * mass Q = 1)
    {r s : ℕ} (hit : Hit P Q p q) (hit' : Hit P Q r s) : p=r ∧ q=s := by
  have h1 := topTwo hp hq e hit
  have h2 := topTwo hp hq e hit'
  constructor
  · by_contra he
    exact lt_asymm (h2 p (mem_union_left _ (mem_erase.mpr ⟨he,hit.1⟩))).1
      (h1 r (mem_union_left _ (mem_erase.mpr ⟨Ne.symm he,hit'.1⟩))).1
  · by_contra he
    exact lt_asymm (h2 q (mem_union_right _ (mem_erase.mpr ⟨he,hit.2.1⟩))).2
      (h1 s (mem_union_right _ (mem_erase.mpr ⟨Ne.symm he,hit'.2.1⟩))).2

#print axioms rule
#print axioms topTwo
#print axioms unique

end E307.SumCase

