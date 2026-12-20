import Cuts

/-! Same-side deletions including the boundary where a side vanishes. -/
namespace E307.Cuts
open Finset
set_option maxHeartbeats 2000000
variable {P Q S T : Bag} {p q a b : ℕ}

theorem sq_exp (n : ℕ) : n^2+1 < 2^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ 2 (n+1)]
    nlinarith [show 0 ≤ (n:ℤ)^2 - 2*n + 1 by nlinarith [sq_nonneg ((n:ℤ)-1)]]

theorem twoSmall (hp : 2≤p) (_hq : p<q)
    (h : p*q ≡ 1 [MOD p+q] ∨ p+q ∣ p*q+1) : p+q ≤ p^2+1 := by
  have hd : p+q ∣ p^2+p*q := ⟨p,by ring⟩
  rcases h with h|h
  · apply Nat.le_of_dvd (by omega)
    exact Nat.modEq_zero_iff_dvd.mp ((h.symm.add_left (p^2)).trans (Nat.modEq_zero_iff_dvd.mpr hd))
  · have h' := (Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr hd).symm
    rw [add_comm (p^2)] at h'
    have hh : 1<p^2 := by nlinarith
    have hd' := (Nat.modEq_iff_dvd' hh.le).mp (Nat.ModEq.add_left_cancel' _ h')
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hh) hd'
    omega

theorem noEmpty (hp : Primes P) (hq : Primes Q) (e : mass P*mass Q=1)
    (h : p ∈ P) (k : q ∈ P) (lt : p<q) (he : (P.erase p).erase q=∅) :
    ¬Hit ∅ Q := by
  intro hit
  have hu := mem_erase_of_ne_of_mem lt.ne' k
  have ha : D P=p*q := by
    rw [←splitD h,←splitD hu,he]
    simp [D,mul_comm]
  have hb : D Q=p+q := by
    rw [exchange hp hq e,SumCase.addN hp h,SumCase.addN (hp.sub (erase_subset p P)) hu,← splitD hu,he]
    simp [D,N]
  have heq : N Q=p*q := (exchange hq hp ((mul_comm _ _).trans e)).symm.trans ha
  have hc : p<Q.card := by
    have hx := (Diff.sizeN hq).1
    rw [heq,hb] at hx
    by_contra! hl
    nlinarith only [hx,Nat.mul_le_mul_right (p+q) hl,Nat.mul_lt_mul_of_pos_left lt (hp p h).pos]
  have hd : p^2+1<D Q := (sq_exp p).trans_le
    ((Nat.pow_le_pow_right (by decide : 0<2) hc).trans
     (pow_card_le_prod Q id _ (fun i hi => (hq i hi).two_le)))
  obtain ⟨h₁,h₂⟩ := signs hp hq e (empty_subset P) (show Q ⊆ Q from fun _ h0 => h0)
  have hz := hit.imp h₁.mp h₂.mp
  rw [sdiff_empty,show Q\Q=∅ by simp,ha,hb,show D ∅=1 by simp [D],one_mul] at hz
  rw [hb] at hd
  exact hd.not_ge (twoSmall (hp p h).two_le lt hz)

theorem noSide (hp : Primes P) (hq : Primes Q) (e : mass P*mass Q=1)
    (h : p ∈ P) (k : q ∈ P) (lt : p<q) : ¬ Hit ((P.erase p).erase q) Q := by
  intro hit
  rcases eq_empty_or_nonempty ((P.erase p).erase q) with he|hn
  · rw [he] at hit
    exact noEmpty hp hq e h k lt he hit
  have hne : Q.Nonempty := by
    by_contra! he
    simp [he,mass] at e
  have hs := (erase_subset q (P.erase p)).trans (erase_subset p P)
  have hc : (P.erase p).erase q ≠ P := by
    intro he
    exact notMem_erase q (P.erase p) (he.symm ▸ k)
  have hh := (thresholds hp hq e hs (show Q ⊆ Q from fun _ h0 => h0) hn hne (.inl hc) hit).1
  have hl := posD (hp.sub hs)
  rw [show Q\Q=∅ by simp,show D ∅=1 by simp [D]] at hh
  omega

theorem swap (h : Hit S T) : Hit T S := by
  unfold Hit
  rw [union_comm,mul_comm,add_comm (D T^2)]
  exact h

theorem cross (hp : Primes P) (hq : Primes Q) (e : mass P*mass Q=1)
    (h : p ∈ P) (k : q ∈ Q) (lt : p<q) :
    Hit (P.erase p) (Q.erase q) ↔ Diff.Hit P Q p q ∨ SumCase.Hit P Q p q := by
  obtain ⟨h1,h2⟩ := signs hp hq e (erase_subset p P) (erase_subset q Q)
  unfold Hit Diff.Hit SumCase.Hit
  rw [h1,h2,sdiff_erase_self h,sdiff_erase_self k,show D {p}=p by simp [D],
    show D {q}=q by simp [D], Nat.modEq_iff_dvd' lt.le]
  simp only [h,k,lt,true_and]

#print axioms noSide
#print axioms cross
end E307.Cuts

