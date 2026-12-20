import Heights
import Mathlib.NumberTheory.Chebyshev
open Finset
namespace E307.PS


/-! A quantitative supply of odd primes. A weak Chebyshev bound suffices. -/
variable {R J : ℕ}

theorem test_primes (hr : 3 ≤ R) (hu : R ≤ 2^J) :
    ∃ P : Finset Aux, (∀ p ∈ P, p.val ≤ R) ∧ 0 < P.card ∧ R ≤ 4*J*P.card := by
  let S := (Nat.primesLE R).erase 2
  let f : (↥S) ↪ Aux := {
    toFun := fun p => ⟨p.val,(Nat.mem_primesLE.mp (mem_erase.mp p.property).2).2,
      (mem_erase.mp p.property).1⟩
    inj' := fun _ _ h => Subtype.ext (congrArg (fun q : Aux => q.val) h) }
  let P := S.attach.map f
  have he : P.card = S.card := by unfold P; rw [card_map,card_attach]
  have hP : 0 < P.card := by
    rw [he]
    exact card_pos.mpr ⟨3,mem_erase.mpr ⟨by decide,Nat.mem_primesLE.mpr ⟨hr,by decide⟩⟩⟩
  refine ⟨P,?_,hP,?_⟩
  · intro p hp
    obtain ⟨u,_,rfl⟩ := mem_map.mp hp
    exact (Nat.mem_primesLE.mp (mem_erase.mp u.property).2).1
  have hπ : P.card + 1 = R.primeCounting := by
    rw [he,← Nat.primesLE_card_eq_primeCounting]
    exact card_erase_add_one (Nat.mem_primesLE.mpr ⟨by omega,by decide⟩)
  have hj : 0 < J := by
    by_contra! h
    rw [show J = 0 by omega,pow_zero] at hu
    omega
  have hR : (1:ℝ) < R := by exact_mod_cast (show 1 < R by omega)
  have hl : 0 < Real.log (R:ℝ) := Real.log_pos hR
  have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₀ := (div_le_iff₀ hl).mp (Chebyshev.pi_ge R)
  have h₁ : Real.log (R:ℝ) ≤ J*Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith) (by exact_mod_cast hu)
  have h₂ : Real.log ((R:ℝ)+1) ≤ Real.log 2 + Real.log (R:ℝ) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have h₃ : (R:ℝ) ≤ (R.primeCounting:ℝ)*J + J + 1 := by
    apply le_of_mul_le_mul_right _ hl₂
    linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) R.primeCounting)]
  have h₄ : R ≤ R.primeCounting*J + J + 1 := by exact_mod_cast h₃
  rw [← hπ] at h₄
  nlinarith [Nat.mul_le_mul_right J hP]

end E307.PS

