import Recurrence

/-! The two endpoints of the collaborator's descent for the difference. -/
namespace E307.Diff
open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {x y a b u v p q K t : ℕ}

def walk (x : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | n+1 => Joint.step x (walk x n)

structure Form (x y a b K : ℕ) : Prop where
  px : 0 < x
  py : 0 < y
  pa : 0 < a
  pb : 0 < b
  pk : 0 < K
  cap : K ≤ x+y
  eq : K+x*a^2 = y*b^2+x*y*a*b
  rel : ∀ z : ℕ, z ∣ a → z ∣ b → z = 1
  div : y ∣ a → y = 1

def End (x y a b K : ℕ) : Prop :=
  (y=2 ∧ K=x+2) ∨ (y=1 ∧ K=1 ∧ ∃ n : ℕ, walk x n = (a,b))

theorem stop (h : Form x y a b K) (ha : a ≤ y*b) : End x y a b K := by
  rcases eq_or_lt_of_le ha with he|he
  · have hb := h.rel b (he ▸ dvd_mul_left b y) (dvd_refl _)
    have hy := h.div (he ▸ dvd_mul_right y b)
    have ha' : a=1 := by rw [he,hy,hb]
    have hk := h.eq
    simp [hy,hb,ha'] at hk
    exact Or.inr ⟨hy,hk,0,by rw [ha',hb];rfl⟩
  · let d := y*b-a
    have hd : 0<d := by omega
    have h1 : d+a=y*b := by omega
    have hk : K=y*b^2+x*(a*d) := by
      have hu := congrArg (fun k => x*a*k) h1
      nlinarith only [hu,h.eq]
    have hy : y ≤ y*b^2 := by simpa using Nat.mul_le_mul_left y (show 1 ≤ b^2 from pow_pos h.pb 2)
    have hx : x ≤ x*(a*d) := by simpa using Nat.mul_le_mul_left x (show 1 ≤ a*d from Nat.mul_pos h.pa hd)
    have hcap := h.cap
    have h2 : b^2=1 := Nat.eq_of_mul_eq_mul_left h.py (by omega)
    have h3 : a*d=1 := Nat.eq_of_mul_eq_mul_left h.px (by omega)
    have hb : b=1 := Nat.eq_one_of_dvd_one ⟨b,by rw [pow_two] at h2; exact h2.symm⟩
    have ha' := Nat.eq_one_of_dvd_one (show a ∣ 1 from ⟨d,h3.symm⟩)
    have hd' := Nat.eq_one_of_dvd_one (show d ∣ 1 from ⟨a,by rw [mul_comm,h3]⟩)
    rw [ha',hd',hb,mul_one] at h1
    exact Or.inl ⟨by omega,by omega⟩

theorem descend (h : Form x y a b K) : End x y a b K := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases hf : a ≤ y*b
    · exact stop h hf
    let c := a-y*b
    have ht : 0<y*b := Nat.mul_pos h.py h.pb
    have hc : 0<c := by omega
    have hl : c+y*b=a := by omega
    have hk : K+x*a*c=y*b^2 := by
      nlinarith only [h.eq,congrArg (fun z => x*a*z) hl]
    have hb : x*c<b := by
      by_contra! hz
      have h2 := Nat.mul_le_mul (Nat.le_of_lt (lt_of_not_ge hf)) hz
      nlinarith only [hk,h2,h.pk]
    let d := b-x*c
    have hd : 0<d := by omega
    have hr : d+x*c=b := by omega
    have hnew : Form x y c d K := by
      refine ⟨h.px,h.py,hc,hd,h.pk,h.cap,?_,?_,?_⟩
      · rw [←hl,←hr] at hk
        nlinarith only [hk]
      · intro z hc' hd'
        have hb' : z ∣ b := hr ▸ dvd_add hd' (dvd_mul_of_dvd_right hc' x)
        exact h.rel z (hl ▸ dvd_add hc' (dvd_mul_of_dvd_right hb' y)) hb'
      · intro hi
        exact h.div (hl ▸ dvd_add hi (dvd_mul_right y b))
    rcases ih c (show c<a by omega) hnew with e|⟨hy,hk',n,hn⟩
    · exact Or.inl e
    · refine Or.inr ⟨hy,hk',n+1,?_⟩
      rw [hy,one_mul] at hl
      rw [walk,hn]
      simp only [Joint.step,add_comm (x*c) d,hr,hl]

#print axioms descend
end E307.Diff
