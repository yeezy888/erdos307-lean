import DiffJacobi

/-! Congruence sieve and odd-square obstruction for the difference walk. -/
namespace E307.Diff
open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {x y a b u v p q K t : ℕ}


open E307.Joint
variable {S T : Bag} {j : ℕ}

theorem squarefree (hs : Primes S) (pp : Nat.Prime p) : ¬p^2 ∣ D S := by
  intro hd
  obtain ⟨k,hk⟩ := hd
  have h0 : p ∣ D S := by rw [hk,pow_two,mul_assoc]; exact dvd_mul_right _ _
  have he := Joint.prime_mem hs pp h0
  have hc := SumCase.cofactor hs he
  have hm : p ∣ D (S.erase p) := by
    apply Nat.dvd_of_mul_dvd_mul_left pp.pos
    rw [mul_comm p (D (S.erase p)),splitD he,hk,pow_two]
    exact dvd_mul_right _ _
  exact pp.coprime_iff_not_dvd.mp hc.symm hm

theorem rank_two (x j : ℕ) : x+2 ∣ (ab x j).1 := by
  induction j with
  | zero => exact dvd_refl _
  | succ j ih =>
    apply (Nat.dvd_add_left ih).mp
    exact ⟨(step x (ab x j)).1, by simp only [ab,step];ring⟩

theorem right_one (h : b ∣ x) (j : ℕ) : (ab x j).2 ≡ 1 [MOD b] := by
  have hu : x ≡ 0 [MOD b] := Nat.modEq_zero_iff_dvd.mpr h
  have hn : (ab 0 j).2=1 := by
    induction j with
    | zero => rfl
    | succ j ih => simp [ab,step,ih]
  have hc := (agree_x hu j).2
  rw [hn] at hc
  exact hc

theorem case_one (h : Branch 1 j S T) : D T%8=5 := by
  have cyc : Agree 72 (ab 1 6) (ab 1 0) := by decide +kernel
  have a := reduce_index cyc (by decide) j
  have ok := h.left (p:=3) (Nat.ModEq.refl _) a (by decide) (by decide)
  have check (k : ℕ) (hk : k<6) : Left 3 1 (ab 1 k) → (ab 1 k).2%8=5 := by
    unfold Left
    interval_cases k <;> decide +kernel
  rw [h.db]
  exact (show (ab 1 j).2 % 8 = (ab 1 (j%6)).2 % 8 from
    Nat.ModEq.of_dvd (by decide : 8∣72) a.2).trans (check _ (Nat.mod_lt _ (by decide)) ok)

theorem detB (h : Branch x j S T) (hg : 1+N S*N T=D S*D T) :
    (D T)^2=1+x*D S*N T := by
  have he : N S=x*D S+D T := by rw [h.na,h.da,h.db]
  have ha : D S=N T+D T := by rw [h.da,h.db,h.nb]
  rw [he] at hg
  nlinarith only [hg,congrArg (fun t => t*D T) ha]

theorem odd_tail (h : Branch x j S T) (hg : 1+N S*N T=D S*D T) (hx : 2≤x) :
    D T%2=1 := by
  by_contra he
  have hp : 2 ∈ T := Joint.prime_mem h.ht Nat.prime_two (by omega)
  have h1 := SumCase.addN h.ht hp
  have h2 := splitD hp
  have ha : D S=N T+D T := by rw [h.da,h.db,h.nb]
  have hb : D T ≤ x*N T :=
    (show D T ≤ 2*N T by omega).trans (Nat.mul_le_mul_right _ hx)
  have hc := Nat.mul_le_mul (show D T ≤ D S by omega) hb
  nlinarith only [hc,detB h hg]

theorem modEight (h : Branch x j S T) (hg : 1+N S*N T=D S*D T)
    (hx : x%8=1) : D T%8=5 := by
  by_cases he : x=1
  · subst x
    exact case_one h
  have ho := odd_tail h hg (by omega)
  have e : x ≡ 1 [MOD 8] := hx
  have cyc : Agree 8 (ab 1 3) (ab 1 0) := by decide +kernel
  have a := (agree_x e j).trans (reduce_index cyc (by decide) j)
  have ok := h.left (p:=2) e a (by decide) (by decide)
  have check (k : ℕ) (hk : k<3) :
      Left 2 1 (ab 1 k) → (ab 1 k).2%2=1 → (ab 1 k).2%8=5 := by
    unfold Left
    interval_cases k <;> decide +kernel
  rw [h.db] at ho ⊢
  have h2 : (ab x j).2%2=(ab 1 (j%3)).2%2 := Nat.ModEq.of_dvd (by decide : 2∣8) a.2
  exact (show (ab x j).2%8=(ab 1 (j%3)).2%8 from a.2).trans
    (check _ (Nat.mod_lt _ (by decide)) ok (h2.symm.trans ho))

theorem no_odd_square (h : Branch x j S T) (hg : 1+N S*N T=D S*D T)
    {s : ℕ} (hs : Odd s) (hsq : x=s^2) : False := by
  have hr : x%8=1 := by
    have hl := Nat.odd_iff.mp hs
    rw [hsq,pow_two,Nat.mul_mod]
    have hu : s%8 = 1 ∨ s%8=3 ∨ s%8=5 ∨ s%8=7 := by omega
    rcases hu with a|a|a|a <;> rw [a]
  have hb := modEight h hg hr
  have h1 : (D T:ℤ) ≡ (1:ℤ) [ZMOD (s:ℤ)] := by
    rw [h.db]
    exact Int.natCast_modEq_iff.mpr (right_one (show s∣x by rw [hsq,pow_two];exact dvd_mul_right _ _) j)
  have hv : jacobiSym (s:ℤ) (D T) = 1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hs (by omega : D T % 4=1),
      jacobiSym.mod_left' (b:=s) h1,jacobiSym.one_left]
  have hn : D S=N T+D T := by rw [h.da,h.db,h.nb]
  have hu := detB h hg
  have hd : D T ∣ (s*N T)^2+1 := by
    apply (Nat.dvd_add_right (dvd_mul_right (D T) (x*N T))).mp
    rw [mul_pow,← hsq]
    have hm : D T*(x*N T)+(x*N T^2+1)=(D T)^2 := by rw [hn] at hu; nlinarith only [hu]
    rw [hm,pow_two]
    exact dvd_mul_right _ _
  apply impossible_root h.ht hb hd
  rw [Nat.cast_mul,jacobiSym.mul_left,hv,one_mul]

#print axioms no_odd_square
end E307.Diff
