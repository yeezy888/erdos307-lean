import PrimeMass

/-! A Vieta descent for deleting one prime on each side, in the sum case. -/
namespace E307.SumCase
open Finset
set_option maxHeartbeats 1200000

structure Form (i j a b K : ℕ) : Prop where
  pi : 0 < i
  pj : 0 < j
  pa : 0 < a
  pb : 0 < b
  pk : 0 < K
  cap : K ≤ i+j
  eq : K + i*j*a*b = i*a^2 + j*b^2
  rel : ∀ z : ℕ, z ∣ a → z ∣ b → z = 1
  da : j ∣ a → j = 1
  db : i ∣ b → i = 1

variable {i j a b K : ℕ}

theorem flip (h : Form i j a b K) : Form j i b a K :=
  ⟨h.pj,h.pi,h.pb,h.pa,h.pk,by rw [add_comm]; exact h.cap,by
    linarith only [h.eq],fun z x y => h.rel z y x,h.db,h.da⟩

theorem step (h : Form i j a b K) (hr : j*b < 2*a) :
    (K=1 ∧ (i=1 ∨ j=1)) ∨ ∃ c : ℕ, c < a ∧ Form i j c b K := by
  rcases lt_trichotomy (j*b) a with x|x|x
  · have ha : i < i*a := by
      have h1 : 1 ≤ j*b := Nat.mul_pos h.pj h.pb
      exact lt_mul_of_one_lt_right h.pi (by omega)
    have hb : j ≤ j*b^2 := by
      have h1 : 1 ≤ b^2 := pow_pos h.pb _
      simpa using Nat.mul_le_mul_left j h1
    have he := Nat.mul_le_mul_left (i*a) (Nat.succ_le_of_lt x)
    exfalso
    nlinarith only [ha,hb,he,h.eq,h.cap]
  · have h1 : j=1 := h.da (x ▸ dvd_mul_right j b)
    have h2 : b=1 := h.rel b (x ▸ dvd_mul_left b j) (dvd_refl _)
    have h3 : a=1 := by rw [← x,h1,h2]
    have e := h.eq
    rw [h1,h2,h3] at e
    refine Or.inl ⟨?_,Or.inr h1⟩
    simp at e
    omega
  · let c := j*b-a
    have he : c+a=j*b := by exact Nat.sub_add_cancel x.le
    have hc : 0 < c := by omega
    refine Or.inr ⟨c,by omega,h.pi,h.pj,hc,h.pb,h.pk,h.cap,?_,?_,?_,h.db⟩
    · have h1 := congrArg (fun t : ℕ => i*t*c) he
      have h2 := congrArg (fun t : ℕ => i*t*a) he
      nlinarith only [h.eq,h1,h2]
    · intro z hz hz'
      have h0 : z ∣ c+a := he ▸ dvd_mul_of_dvd_right hz' j
      exact h.rel z ((Nat.dvd_add_right hz).mp h0) hz'
    · intro hz
      have h0 : j ∣ c+a := he ▸ dvd_mul_right j b
      exact h.da ((Nat.dvd_add_right hz).mp h0)

theorem descent (h : Form i j a b K) : K=1 ∧ (i=1 ∨ j=1) := by
  suffices h0 : ∀ t : ℕ, ∀ a b, a+b ≤ t → Form i j a b K → K=1 ∧ (i=1 ∨ j=1) from
    h0 (a+b) a b le_rfl h
  intro t
  induction t with
  | zero =>
    intro a b hab h
    have hp := h.pa
    omega
  | succ t ih =>
    intro a b hab h
    by_cases h1 : j*b < 2*a
    · rcases step h h1 with e|⟨c,hc,f⟩
      · exact e
      · exact ih c b (by omega) f
    · have h2 : i*a < 2*b := by
        by_contra! hx
        have ht := Nat.mul_le_mul_left (i*a) (le_of_not_gt h1)
        have ht' := Nat.mul_le_mul_left (j*b) hx
        nlinarith only [ht,ht',h.eq,h.pk]
      rcases step (flip h) h2 with e|⟨c,hc,f⟩
      · exact ⟨e.1,e.2.symm⟩
      · exact ih a c (by omega) (flip f)

#print axioms descent

end E307.SumCase

