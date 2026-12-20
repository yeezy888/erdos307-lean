import DiffRule

/-! Arbitrary deletions on the two sides of an actual solution. -/
namespace E307.Cuts
open Finset
set_option maxHeartbeats 1800000
variable {a b m n h u U : ℕ}
variable {P Q S T : Bag}

theorem cop (hp : Primes P) (hq : Primes Q) (hd : Disjoint P Q) :
    Nat.Coprime (D P) (D Q) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp'
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq'
  exact (Nat.coprime_primes (hp p hp') (hq q hq')).mpr
    (by rintro rfl; exact disjoint_left.mp hd hp' hq')

theorem decomp (hs : S ⊆ P) : D S*D (P\S)=D P :=
  (mul_comm _ _).trans (prod_sdiff hs)

theorem exchangeCut (hp : Primes P) (hq : Primes Q) (e : mass P*mass Q=1)
    (hs : S ⊆ P) (ht : T ⊆ Q) :
    D (P\S)*N S+D S*N (P\S) = D T*D (Q\T) := by
  rw [decomp ht,exchange hp hq e,mul_comm (D S),add_comm,
    ← Diff.union_num (hp.sub sdiff_subset) (hp.sub hs) sdiff_disjoint,sdiff_union_of_subset hs]

theorem localMod (hp : Primes P) (hq : Primes Q) (e : mass P*mass Q=1)
    (hs : S ⊆ P) (ht : T ⊆ Q) :
    D (P\S) * N (S ∪ T) ≡ D T^2*D (Q\T) [MOD D S] := by
  have hd := (separated hp hq e).mono hs ht
  have addzero (w : ℕ) := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (D S) w)
  have hm := exchangeCut hp hq e hs ht
  have hz := (Nat.ModEq.refl (D (P\S)*N S)).add (addzero (N (P\S)))
  rw [hm,add_zero] at hz
  rw [Diff.union_num (hp.sub hs) (hq.sub ht) hd, mul_add]
  have hdv : D S ∣ D (P\S)*(D S*N T) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have h1 := (Nat.ModEq.refl (D (P\S)*(N S*D T))).add (Nat.modEq_zero_iff_dvd.mpr hdv)
  rw [add_zero] at h1
  refine h1.trans ?_
  rw [← mul_assoc,show D T^2*D (Q\T)=D T*D (Q\T)*D T by ring]
  exact hz.symm.mul_right _

theorem cancel (hm : Nat.Coprime a m) (h₁ : Nat.Coprime a b)
    (he : m*h ≡ b^2*n [MOD a]) :
    (h ≡ a^2+b^2 [MOD a] ↔ m ≡ n [MOD a]) ∧
    (h+(a^2+b^2) ≡ 0 [MOD a] ↔ m+n ≡ 0 [MOD a]) := by
  have hc : m*(a^2+b^2) ≡ b^2*m [MOD a] := by
    rw [mul_add,mul_comm m (b^2)]
    have ht : a ∣ m*a^2 := dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr ht).add_right (b^2*m)
  have eq : m*(h+(a^2+b^2)) ≡ b^2*(m+n) [MOD a] := by
    rw [mul_add,mul_add (b^2),add_comm (b^2*m)]
    exact he.add hc
  constructor
  · constructor
    · intro h'
      exact Nat.ModEq.cancel_left_of_coprime (h₁.pow_right 2)
        (hc.symm.trans (((h'.mul_left m).symm).trans he))
    · intro h'
      exact Nat.ModEq.cancel_left_of_coprime hm
        (he.trans (((h'.mul_left (b^2)).symm).trans hc.symm))
  · constructor
    · intro h'
      apply Nat.ModEq.cancel_left_of_coprime (h₁.pow_right 2)
      rw [mul_zero]
      simpa only [mul_zero] using eq.symm.trans (h'.mul_left m)
    · intro h'
      apply Nat.ModEq.cancel_left_of_coprime hm
      rw [mul_zero]
      simpa only [mul_zero] using eq.trans (h'.mul_left (b^2))

theorem signs (hp : Primes P) (hq : Primes Q) (e : mass P*mass Q=1)
    (hs : S ⊆ P) (ht : T ⊆ Q) :
    (N (S ∪ T) ≡ D S^2+D T^2 [MOD D S*D T] ↔ D (P\S) ≡ D (Q\T) [MOD D S*D T]) ∧
    (D S*D T ∣ N (S ∪ T)+(D S^2+D T^2) ↔ D S*D T ∣ D (P\S)+D (Q\T)) := by
  have hc := cop (hp.sub hs) (hq.sub ht) ((separated hp hq e).mono hs ht)
  obtain ⟨h1,h2⟩ := cancel (cop (hp.sub hs) (hp.sub sdiff_subset) disjoint_sdiff)
    hc (localMod hp hq e hs ht)
  obtain ⟨g1,g2⟩ := cancel (cop (hq.sub ht) (hq.sub sdiff_subset) disjoint_sdiff)
    hc.symm (localMod hq hp ((mul_comm _ _).trans e) ht hs)
  rw [union_comm,add_comm (D T^2)] at g1 g2
  rw [add_comm (D (Q\T))] at g2
  rw [← Nat.modEq_zero_iff_dvd,← Nat.modEq_zero_iff_dvd]
  simp only [← Nat.modEq_and_modEq_iff_modEq_mul hc,h1,h2,g1,g2,
    Nat.ModEq.comm (a:=D (Q\T)) (b:=D (P\S)),and_self]


theorem posN (hp : Primes P) (hb : P.Nonempty) : 0<N P := by
  obtain ⟨p,h⟩ := hb
  rw [SumCase.addN hp h]
  exact Nat.add_pos_right _ (posD (hp.sub (erase_subset p P)))

theorem distinct (hp : Primes P) (hq : Primes Q) (e : mass P*mass Q=1)
    (cut : S≠P ∨ T≠Q) (hs : S ⊆ P) (ht : T ⊆ Q) :
    D (P\S) ≠ D (Q\T) := by
  have hc := cop (hp.sub (sdiff_subset (t:=S))) (hq.sub (sdiff_subset (t:=T)))
    ((separated hp hq e).mono sdiff_subset sdiff_subset)
  intro h
  have hx := hc.eq_one_of_dvd (dvd_of_eq h)
  rcases cut with h'|h'
  · have hv : (P\S).Nonempty := sdiff_nonempty.mpr (fun h0 => h' (Subset.antisymm hs h0))
    have hm := hp.sub (sdiff_subset (t:=S))
    have := Diff.more hm (posN hm hv)
    omega
  · have hv : (Q\T).Nonempty := sdiff_nonempty.mpr (fun h0 => h' (Subset.antisymm ht h0))
    have hm := hq.sub (sdiff_subset (t:=T))
    have := Diff.more hm (posN hm hv)
    omega

theorem large (hd : m ≠ n) (h : m ≡ n [MOD a*b] ∨ a*b ∣ m+n)
    (hm : 0<m) : a*b ≤ m+n := by
  rcases h with h|h
  · rcases lt_or_gt_of_ne hd with h'|h'
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h') ((Nat.modEq_iff_dvd' h'.le).mp h)
      omega
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h') ((Nat.modEq_iff_dvd' h'.le).mp h.symm)
      omega
  · exact Nat.le_of_dvd (by omega) h

theorem bigger (ha : 1<a) (hb : 1<b) (hu : 0<u) (hU : 1<m → 0<U)
    (h : m*u+a*U=b*n) (hc : Nat.Coprime a n) (hd : a*b≤m+n) : a<n := by
  by_contra! ht
  have he : n<a := lt_of_le_of_ne ht (by
    intro he
    exact ha.ne (hc.eq_one_of_dvd (dvd_of_eq he.symm)).symm)
  by_cases hm : 1<m
  · have hl : m+a ≤ b*n := by
      rw [← h]
      exact add_le_add (by simpa using Nat.mul_le_mul_left m (show 1≤u from hu))
        (by simpa using Nat.mul_le_mul_left a (show 1≤U from hU hm))
    nlinarith only [hl,hd,he,Nat.mul_le_mul_left b ht]
  · nlinarith only [hm,he,hd,Nat.mul_lt_mul_of_pos_left hb (show 0<a by omega)]

def Hit (S T : Bag) : Prop :=
  N (S ∪ T) ≡ D S^2+D T^2 [MOD D S*D T] ∨ D S*D T ∣ N (S ∪ T)+(D S^2+D T^2)

theorem thresholds (hp : Primes P) (hq : Primes Q) (e : mass P*mass Q=1)
    (hs : S ⊆ P) (ht : T ⊆ Q) (hs' : S.Nonempty) (ht' : T.Nonempty)
    (cut : S≠P ∨ T≠Q) (hit : Hit S T) :
    D S < D (Q\T) ∧ D T < D (P\S) := by
  have hu := posN (hp.sub hs) hs'
  have hv := posN (hq.sub ht) ht'
  have ha := Diff.more (hp.sub hs) hu
  have hb := Diff.more (hq.sub ht) hv
  have hp' := hp.sub (sdiff_subset (t:=S))
  have hq' := hq.sub (sdiff_subset (t:=T))
  have pn {R : Bag} (hr : Primes R) (hl : 1<D R) : 0<N R := by
    apply posN hr
    by_contra! h
    simp [h,D] at hl
  obtain ⟨h1,h2⟩ := signs hp hq e hs ht
  have hc := separated hp hq e
  have hl := large (distinct hp hq e cut hs ht) (hit.imp h1.mp h2.mp) (posD hp')
  exact ⟨bigger ha hb hu (pn hp') (exchangeCut hp hq e hs ht)
     (cop (hp.sub hs) hq' (hc.mono hs sdiff_subset)) hl,
    bigger hb ha hv (pn hq') (exchangeCut hq hp ((mul_comm _ _).trans e) ht hs)
      (cop (hq.sub ht) hp' (hc.symm.mono ht sdiff_subset))
      (by rw [mul_comm,add_comm];exact hl)⟩

theorem belowBoth (hp : Primes P) (hq : Primes Q) (e : mass P*mass Q=1)
    (hs : S ⊆ P) (ht : T ⊆ Q) (hs' : S.Nonempty) (ht' : T.Nonempty)
    (cut : S≠P ∨ T≠Q) (hit : Hit S T) :
    D (S ∪ T) < min (D P) (D Q) := by
  obtain ⟨h,k⟩ := thresholds hp hq e hs ht hs' ht' cut hit
  have he : D (S ∪ T) = D S*D T := prod_union ((separated hp hq e).mono hs ht)
  rw [he,← decomp hs,← decomp ht]
  exact lt_min (Nat.mul_lt_mul_of_pos_left k (posD (hp.sub hs)))
    (by rw [mul_comm (D S)];exact Nat.mul_lt_mul_of_pos_left h (posD (hq.sub ht)))

#print axioms signs
#print axioms thresholds
#print axioms belowBoth
end E307.Cuts

