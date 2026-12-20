import TwoSide

/-! A single exceptional unordered pair for both signs on the whole support. -/
namespace E307.Cuts
open Finset
set_option maxHeartbeats 2200000
variable {P Q S T : Bag} {p q r s : ℕ}

def rest (P : Bag) (p q : ℕ) : Bag := (P.erase p).erase q

def Pair (P Q : Bag) (p q : ℕ) : Prop :=
  p ∈ P ∪ Q ∧ q ∈ P ∪ Q ∧ p<q ∧ Hit (rest P p q) (rest Q p q)

theorem oriented (hp : Primes P) (hq : Primes Q) (e : mass P*mass Q=1)
    (h : p ∈ P) (k : q ∈ Q) :
    rest P p q=P.erase p ∧ rest Q p q=Q.erase q := by
  have hd := disjoint_left.mp (separated hp hq e)
  exact ⟨erase_eq_of_notMem (fun hh => hd (mem_erase.mp hh).2 k),
    by rw [rest,erase_eq_of_notMem (show p∉Q from fun hh => hd h hh)]⟩

theorem casesPair (hp : Primes P) (hq : Primes Q) (e : mass P*mass Q=1)
    (h : Pair P Q p q) : (p∈P ∧ q∈Q) ∨ (p∈Q ∧ q∈P) := by
  obtain ⟨h,k,lt,hit⟩ := h
  have hd := disjoint_left.mp (separated hp hq e)
  rcases mem_union.mp h with h|h <;> rcases mem_union.mp k with k|k
  · have he : rest Q p q = Q := by
      rw [rest,erase_eq_of_notMem (show p∉Q from hd h),erase_eq_of_notMem (show q∉Q from hd k)]
    rw [he] at hit
    exact (noSide hp hq e h k lt hit).elim
  · exact .inl ⟨h,k⟩
  · exact .inr ⟨h,k⟩
  · have he : rest P p q = P := by
      rw [rest,erase_eq_of_notMem (show p∉P from fun hh => hd hh h),
        erase_eq_of_notMem (show q∉P from fun hh => hd hh k)]
    rw [he] at hit
    exact (noSide hq hp ((mul_comm _ _).trans e) h k lt (swap hit)).elim

def Exceptional (S T : Bag) (p q : ℕ) : Prop :=
  1+N S*N T=D S*D T ∧
  (∀ z ∈ S ∪ T, z<p ∧ z<q) ∧
  (N (S ∪ T) ≡ D S^2+D T^2 [MOD D S*D T] →
    (∃ k : ℕ, (k=4 ∨ 10≤k) ∧ N (S ∪ T)=D S^2+D T^2+k*(D S*D T)) ∧
    6<mass (S ∪ T))

theorem exceptionCross (hp : Primes P) (hq : Primes Q) (e : mass P*mass Q=1)
    (h : p ∈ P) (k : q ∈ Q) (lt : p<q) (hit : Hit (P.erase p) (Q.erase q)) :
    Exceptional (P.erase p) (Q.erase q) p q := by
  have hg : 1 + N (P.erase p)*N (Q.erase q)=D (P.erase p)*D (Q.erase q) ∧
      p = D (Q.erase q)^2+D (P.erase p)*N (Q.erase q) := by
    rcases (cross hp hq e h k lt).mp hit with h'|h'
    · have hr := Diff.realize hp hq e h'
      exact ⟨hr.gap,hr.ep⟩
    · have hr := SumCase.rule hp hq e h'
      exact ⟨hr.1,hr.2.1⟩
  refine ⟨hg.1,?_,?_⟩
  · have ha := posD (hp.sub (erase_subset p P))
    have hb := posD (hq.sub (erase_subset q Q))
    have hv := SumCase.nontrivial hq hp ((mul_comm _ _).trans e) k h
    have h1 := Nat.mul_le_mul_left (D (P.erase p)) (show 1 ≤ N (Q.erase q) from hv)
    have h2 : D (Q.erase q) ≤ D (Q.erase q)^2 := by nlinarith
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · have := Nat.le_of_dvd ha (dvdD hx)
      omega
    · have := Nat.le_of_dvd hb (dvdD hx)
      omega
  · intro he
    have hs := (signs hp hq e (erase_subset p P) (erase_subset q Q)).1.mp he
    rw [sdiff_erase_self h,sdiff_erase_self k,show D {p}=p by simp [D],
      show D {q}=q by simp [D], Nat.modEq_iff_dvd' lt.le] at hs
    have hh : Diff.Hit P Q p q := ⟨h,k,lt,hs⟩
    exact ⟨Diff.excess hp hq e hh,Diff.more_six hp hq e hh⟩

theorem classifyPair (hp : Primes P) (hq : Primes Q) (e : mass P*mass Q=1)
    (h : Pair P Q p q) : Exceptional (rest P p q) (rest Q p q) p q := by
  have hit := h.2.2.2
  have e' := (mul_comm _ _).trans e
  rcases casesPair hp hq e h with ⟨hp',hq'⟩|⟨hp',hq'⟩
  · obtain ⟨a,b⟩ := oriented hp hq e hp' hq'
    rw [a,b] at hit ⊢
    exact exceptionCross hp hq e hp' hq' h.2.2.1 hit
  · obtain ⟨a,b⟩ := oriented hq hp e' hp' hq'
    rw [a,b] at hit ⊢
    have hv := exceptionCross hq hp e' hp' hq' h.2.2.1 (swap hit)
    unfold Exceptional
    rw [union_comm,mul_comm (N (P.erase q)),mul_comm (D (P.erase q)),add_comm (D (P.erase q)^2)]
    exact hv

theorem uniquePair (hp : Primes P) (hq : Primes Q) (e : mass P*mass Q=1)
    (h : Pair P Q p q) (k : Pair P Q r s) : p=r ∧ q=s := by
  have a := (classifyPair hp hq e h).2.1
  have b := (classifyPair hp hq e k).2.1
  have c := h.2.2.1
  have d := k.2.2.1
  have incl {x y z : ℕ} (hx : x∈P ∪ Q) (hy : x≠y) (hz : x≠z) :
      x ∈ rest P y z ∪ rest Q y z := by
    simpa [rest, hy,hz] using hx
  have eq : q=s := by
    rcases lt_trichotomy q s with h'|h'|h'
    · have := (a s (incl k.2.1 (by omega) h'.ne')).2
      omega
    · exact h'
    · have := (b q (incl h.2.1 (by omega) h'.ne')).2
      omega
  refine ⟨?_,eq⟩
  by_contra h'
  exact lt_asymm (a r (incl k.1 (Ne.symm h') (by omega))).1 (b p (incl h.1 h' (by omega))).1

theorem noEquality (hp : Primes P) (hq : Primes Q) (e : mass P*mass Q=1)
    (h : p ∈ P ∪ Q) (k : q ∈ P ∪ Q) (lt : p<q) :
    N (rest P p q ∪ rest Q p q) ≠ D (rest P p q)^2+D (rest Q p q)^2 := by
  intro he
  have hit : Pair P Q p q := ⟨h,k,lt,.inl (by rw [he])⟩
  have hm := (classifyPair hp hq e hit).2.2 (by rw [he])
  obtain ⟨j,hj,hj'⟩ := hm.1
  have hh := Nat.mul_pos (show 0<j by omega)
    (Nat.mul_pos (posD (hp.sub ((erase_subset q _).trans (erase_subset p _))))
      (posD (hq.sub ((erase_subset q _).trans (erase_subset p _)))))
  unfold rest at he hj'
  omega

#print axioms casesPair
#print axioms classifyPair
#print axioms uniquePair
#print axioms noEquality
end E307.Cuts

