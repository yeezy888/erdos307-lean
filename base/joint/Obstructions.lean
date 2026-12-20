import Residues

/-! Small-prime obstructions for all indices in three arithmetic progressions. -/
namespace E307.Joint
set_option maxHeartbeats 16000000
set_option maxRecDepth 12000

variable {x j : ℕ} {S T : Bag}

theorem test3 (i : ℕ) (hi : i < 10) :
    ¬(Left 5 3 (ab 3 i) ∧
      KeepsQ 101 3 (ab 3 i)) := by
  unfold Left KeepsQ
  interval_cases i <;> decide +kernel

theorem avoid3 (h : Branch x j S T) : x % 2525 ≠ 3 := by
  intro he
  have hx : 3 ≤ x := by omega
  have e : x ≡ 3 [MOD 2525] := he
  have ht : Agree 2525 (ab 3 10) (ab 3 0) := by decide +kernel
  have u := (agree_x e j).trans (reduce_index ht (by decide) j)
  exact test3 (j%10) (Nat.mod_lt _ (by decide))
    ⟨h.left (p := 5) e u (by decide) (by decide),
     h.keepsQ (p := 101) hx e u (by decide +kernel) (by decide) (by decide)⟩

theorem test4 (i : ℕ) (hi : i < 30) :
    ¬(Left 3 4 (ab 4 i) ∧
      Right 5 (ab 4 i) ∧
      KeepsP 31 (ab 4 i)) := by
  unfold Left Right KeepsP
  interval_cases i <;> decide +kernel

theorem avoid4 (h : Branch x j S T) : x % 6975 ≠ 4 := by
  intro he
  have hx : 3 ≤ x := by omega
  have e : x ≡ 4 [MOD 6975] := he
  have ht : Agree 6975 (ab 4 30) (ab 4 0) := by decide +kernel
  have u := (agree_x e j).trans (reduce_index ht (by decide) j)
  exact test4 (j%30) (Nat.mod_lt _ (by decide))
    ⟨h.left (p := 3) e u (by decide) (by decide),
     h.right (p := 5) u (by decide) (by decide),
     h.keepsP (p := 31) hx u (by decide +kernel) (by decide) (by decide)⟩

theorem test8 (i : ℕ) (hi : i < 4) :
    ¬(Left 2 8 (ab 8 i) ∧
      KeepsP 7 (ab 8 i)) := by
  unfold Left KeepsP
  interval_cases i <;> decide +kernel

theorem avoid8 (h : Branch x j S T) : x % 28 ≠ 8 := by
  intro he
  have hx : 3 ≤ x := by omega
  have e : x ≡ 8 [MOD 28] := he
  have ht : Agree 28 (ab 8 4) (ab 8 0) := by decide +kernel
  have u := (agree_x e j).trans (reduce_index ht (by decide) j)
  exact test8 (j%4) (Nat.mod_lt _ (by decide))
    ⟨h.left (p := 2) e u (by decide) (by decide),
     h.keepsP (p := 7) hx u (by decide +kernel) (by decide) (by decide)⟩

theorem restrictions (h : Branch x j S T) :
    x % 2525 ≠ 3 ∧ x % 6975 ≠ 4 ∧ x % 28 ≠ 8 :=
  ⟨avoid3 h,avoid4 h,avoid8 h⟩

#print axioms restrictions

end E307.Joint

