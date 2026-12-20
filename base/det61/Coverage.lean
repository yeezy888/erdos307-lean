import Checks
/-! Completeness of the binary search, including branches pruned by upper bounds. -/
namespace E307.Det
open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
set_option exponentiation.threshold 4096
def ps := candidates 2 800
def Z := (tally ps).1
def wt (p : ℕ) := Z / p
def enough (m : ℕ) : Prop := (2*B0-2)*Z ≤ m*B0
def top : List ℕ → ℕ → ℕ
  | [],_ => 0
  | _::_,0 => 0
  | x::xs,k+1 => wt x + top xs k

def check : List ℕ → ℕ → ℕ → ℕ → ℕ → Option ℕ
  | _,0,m,d,e =>
    if Nat.ble ((2*B0-2)*Z) (m*B0) then
      if packet d (d*m/Z) (e % 2^2048) then some (e / 2^2048) else none
    else some e
  | [],_+1,_,_,e => some e
  | p::xs,k+1,m,d,e =>
    if Nat.ble ((2*B0-2)*Z) ((m + top (p::xs) (k+1))*B0) then
      match check xs k (m+wt p) (d*p) e with
      | none => none
      | some r => check xs (k+1) m d r
    else some e

def Pass (xs : List ℕ) (k m d : ℕ) : Prop :=
  ∀ U : Bag, (∀ p ∈ U, p ∈ xs) → U.card = k → enough (m + ∑ p ∈ U, wt p) →
    ∃ e : ℕ, packet (d*D U) (d*D U*(m + ∑ p ∈ U, wt p)/Z) e = true

theorem join {p k m d : ℕ} {xs : List ℕ}
    (l : Pass xs k (m+wt p) (d*p)) (r : Pass xs (k+1) m d) : Pass (p::xs) (k+1) m d := by
  intro U hU hc hs
  by_cases hp : p ∈ U
  · have he : m + ∑ j ∈ U, wt j = m + wt p + ∑ j ∈ U.erase p, wt j := by
      rw [add_assoc, add_sum_erase _ _ hp]
    have heD : d * D U = d * p * D (U.erase p) := by
      rw [← splitD hp]; ring
    rw [he] at hs ⊢
    rw [heD]
    apply l _ _ _ hs
    · intro j hj
      exact (List.mem_cons.mp (hU j (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
    · rw [card_erase_of_mem hp,hc,Nat.add_sub_cancel]
  · apply r _ _ hc hs
    intro j hj
    exact (List.mem_cons.mp (hU j hj)).resolve_left (fun e => hp (e ▸ hj))

theorem top_more {xs : List ℕ} {p : ℕ} (h : ∀ x ∈ xs, wt x ≤ wt p) (k : ℕ) :
    top xs (k+1) ≤ wt p + top xs k := by
  induction xs generalizing k with
  | nil => simp [top]
  | cons x xs ih =>
    cases k with
    | zero => cases xs <;> simpa [top] using h x (by simp)
    | succ k =>
      simp only [top]
      have := ih (fun y hy => h y (List.mem_cons_of_mem x hy)) k
      omega

def Ordered (xs : List ℕ) := xs.Pairwise (fun p q => wt q ≤ wt p)

theorem top_ok {xs : List ℕ} (h : Ordered xs) (U : Bag) (hh : ∀ p ∈ U, p ∈ xs) :
    (∑ p ∈ U, wt p) ≤ top xs U.card := by
  induction xs generalizing U with
  | nil =>
    have hu : U = ∅ := eq_empty_of_forall_notMem (fun p hp => by simpa using hh p hp)
    simp [hu,top]
  | cons p xs ih =>
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp h
    by_cases hp : p ∈ U
    · have hs : ∀ j ∈ U.erase p, j ∈ xs := by
        intro j hj
        exact (List.mem_cons.mp (hh j (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
      rw [← add_sum_erase _ wt hp, ← card_erase_add_one hp, top]
      exact Nat.add_le_add_left (ih h2 _ hs) _
    · have hs : ∀ j ∈ U, j ∈ xs := by
        intro j hj
        exact (List.mem_cons.mp (hh j hj)).resolve_left (fun e => hp (e ▸ hj))
      apply (ih h2 _ hs).trans
      cases U.card with
      | zero => cases xs <;> simp [top]
      | succ k => exact top_more h1 k

theorem empty_ok {xs m d e r} (h : check xs 0 m d e = some r) : Pass xs 0 m d := by
  intro U _ hc hm
  rw [Finset.card_eq_zero.mp hc, sum_empty, add_zero] at hm ⊢
  rw [show D ∅ = 1 by simp [D], mul_one]
  cases xs <;> rw [check, if_pos (Nat.ble_eq.mpr hm)] at h <;>
    split at h
  all_goals cases h
  all_goals rename_i ht; exact ⟨_,ht⟩

theorem sound {xs : List ℕ} {k m d e r : ℕ} (hs : Ordered xs)
    (h : check xs k m d e = some r) : Pass xs k m d := by
  induction xs generalizing k m d e r with
  | nil =>
    cases k with
    | zero => exact empty_ok h
    | succ k =>
      intro U hu hc _
      have hu' : U = ∅ := eq_empty_of_forall_notMem (fun p hp => by simpa using hu p hp)
      simp [hu'] at hc
  | cons p xs ih =>
    cases k with
    | zero => exact empty_ok h
    | succ k =>
      have ht : Ordered xs := (List.pairwise_cons.mp hs).2
      rw [check] at h
      split at h
      · cases he : check xs k (m+wt p) (d*p) e with
        | none => simp [he] at h
        | some t =>
          simp only [he] at h
          exact join (ih ht he) (ih ht h)
      · rename_i hn
        intro U hu hc hm
        have hz := top_ok hs U hu
        rw [hc] at hz
        apply False.elim
        exact hn (Nat.ble_eq.mpr (le_trans hm (Nat.mul_le_mul_right _ (Nat.add_le_add_left hz _))))

def suffix (i : ℕ) := ps.drop i
theorem sorted (i : ℕ) : Ordered (suffix i) := by
  have h : ps.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  unfold Ordered suffix
  apply List.Pairwise.drop
  apply h.imp_of_mem
  intro a b ha _ hab
  have hp : 0 < a := Nat.lt_of_lt_of_le (by decide : 0 < 2)
    (fits (lo := 2) (hi := 800) (List.mem_toFinset.mpr ha)).1
  exact Nat.div_le_div_left hab.le hp

theorem merge {i k m d t p b : ℕ}
    (h : suffix i = p :: suffix (i+1) ∧ m + wt p = t ∧ d*p = b)
    (l : Pass (suffix (i+1)) k t b) (r : Pass (suffix (i+1)) (k+1) m d) :
    Pass (suffix i) (k+1) m d := by
  rw [h.1]
  rw [← h.2.1,← h.2.2] at l
  exact join l r

theorem leaf {i k m d : ℕ} (data : ℕ) (h : check (suffix i) k m d data = some 0) :
    Pass (suffix i) k m d := sound (sorted i) h

end E307.Det

