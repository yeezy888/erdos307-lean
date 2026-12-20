import Erdos307
/-! Verify rational approximations near the lower root, including coverage. -/
namespace E307.CF
open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
set_option exponentiation.threshold 4096
def ps := candidates 2 800
def Z := (tally ps).1
def B0 : ℕ := 10^18
def K : ℕ := 5*10^54
def L : ℕ := 6*10^58
def wt (p : ℕ) := Z / p
def enough (m : ℕ) : Prop := (2*B0-2)*Z ≤ m*B0
def Gate (m a b : ℕ) : Prop :=
  2*Z ≤ m ∧ 0 < a ∧ a < b ∧ b*b ≤ L*(b-a) ∧
  K*(Z*(a*a+b*b)) ≤ K*(m*a*b)+Z*(b-a) ∧
  K*(m*a*b) ≤ K*(Z*(a*a+b*b))+Z*(b-a) ∧
  (Z*a)%b ≠ 0 ∧ (Z*b)%a ≠ 0

def test (m a b : ℕ) : Bool :=
  Nat.ble (2*Z) m && Nat.blt 0 a && Nat.blt a b && Nat.ble (b*b) (L*(b-a)) &&
  Nat.ble (K*(Z*(a*a+b*b))) (K*(m*a*b)+Z*(b-a)) &&
  Nat.ble (K*(m*a*b)) (K*(Z*(a*a+b*b))+Z*(b-a)) &&
  Nat.blt 0 ((Z*a)%b) && Nat.blt 0 ((Z*b)%a)

theorem test_ok {m a b} (h : test m a b = true) : Gate m a b := by
  simp [test, Nat.ble_eq, Nat.blt_eq, and_assoc] at h
  simpa [Gate, Nat.pos_iff_ne_zero] using h

def top : List ℕ → ℕ → ℕ
  | [],_ => 0
  | _::_,0 => 0
  | x::xs,k+1 => wt x + top xs k

def check : List ℕ → ℕ → ℕ → ℕ → Option ℕ
  | _,0,m,e =>
    if Nat.ble ((2*B0-2)*Z) (m*B0) then
      if test m (e % 2^192) ((e / 2^192) % 2^192) then some (e / 2^384) else none
    else some e
  | [],_+1,_,e => some e
  | p::xs,k+1,m,e =>
    if Nat.ble ((2*B0-2)*Z) ((m + top (p::xs) (k+1))*B0) then
      match check xs k (m+wt p) e with
      | none => none
      | some r => check xs (k+1) m r
    else some e

def Pass (xs : List ℕ) (k m : ℕ) : Prop :=
  ∀ U : Bag, (∀ p ∈ U, p ∈ xs) → U.card = k → enough (m + ∑ p ∈ U, wt p) →
    ∃ a b : ℕ, Gate (m + ∑ p ∈ U, wt p) a b

theorem join {p k m : ℕ} {xs : List ℕ}
    (l : Pass xs k (m+wt p)) (r : Pass xs (k+1) m) : Pass (p::xs) (k+1) m := by
  intro U hU hc hs
  by_cases hp : p ∈ U
  · have he : m + ∑ j ∈ U, wt j = m + wt p + ∑ j ∈ U.erase p, wt j := by
      rw [add_assoc, add_sum_erase _ _ hp]
    rw [he] at hs ⊢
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

theorem empty_ok {xs m e r} (h : check xs 0 m e = some r) : Pass xs 0 m := by
  intro U _ hc hm
  rw [Finset.card_eq_zero.mp hc, sum_empty, add_zero] at hm ⊢
  cases xs <;> rw [check, if_pos (Nat.ble_eq.mpr hm)] at h <;>
    split at h
  all_goals cases h
  all_goals rename_i ht; exact ⟨_,_,test_ok ht⟩

theorem sound {xs : List ℕ} {k m e r : ℕ} (hs : Ordered xs)
    (h : check xs k m e = some r) : Pass xs k m := by
  induction xs generalizing k m e r with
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
      · cases he : check xs k (m+wt p) e with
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

theorem merge {i k m t p : ℕ}
    (h : suffix i = p :: suffix (i+1) ∧ m + wt p = t)
    (l : Pass (suffix (i+1)) k t) (r : Pass (suffix (i+1)) (k+1) m) :
    Pass (suffix i) (k+1) m := by
  rw [h.1]
  rw [← h.2] at l
  exact join l r

theorem leaf {i k m : ℕ} (data : ℕ) (h : check (suffix i) k m data = some 0) :
    Pass (suffix i) k m := sound (sorted i) h

end E307.CF
