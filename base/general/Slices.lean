import Hyperbola

open Finset
namespace E307.Shift
variable {A B S T : Bag} {a b d p n m K J u c : ℕ} {w : ℕ → ℕ}
variable {z : ℤ} {X L H : ℕ}

variable {F : Finset (Bag × Bag)} {x y : Bag × Bag} {r s V : ℕ}


theorem pair_tally (f : ℕ → ℕ → Finset (Bag × Bag)) (hu : 0 < u)
    (hf : ∀ x ∈ F, Sol x ∧ L ≤ D x.1 ∧ D x.1 ≤ L+X)
    (hp : ∀ x ∈ F, ∀ y ∈ F, Parallel x y)
    (hsub : F ⊆ (range V).biUnion (fun i => (range (V/(i+1))).biUnion (f i)))
    (hdef : ∀ i j, ∀ x ∈ f i j, x ∈ F ∧ PairTag u (i+1) (j+1) x) :
    F.card ≤ (Nat.log 2 V + 1)*(V+2*X/u) := by
  have rows (i : ℕ) :
      ((range (V/(i+1))).biUnion (f i)).card ≤ V/(i+1)+(2*X/u)/(i+1) := by
    refine le_trans card_biUnion_le (row_sum (V:=V) (f:=fun j => (f i j).card)
      (X:=X) (Nat.succ_pos _) hu ?_ ?_)
    · intro j h
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨hx,ha⟩ := hdef i j x hx
      obtain ⟨hy,hb⟩ := hdef i j y hy
      exact sol_inj (hf x hx).1 (hf y hy).1 ((ha.2.2 h).trans (hb.2.2 h).symm)
    · intro j
      have h₁ : Set.InjOn (fun y : Bag × Bag => D y.1) (↑(f i j)) :=
        fun x hx y hy h => sol_inj (hf x (hdef i j x hx).1).1 (hf y (hdef i j y hy).1).1 h
      rw [← card_image_of_injOn h₁]
      refine one_class (L:=L) (by positivity) ?_ ?_
      · intro n hn
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
        exact (hf _ (hdef i j x hx).1).2
      · intro n hn m hm
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hm
        obtain ⟨hx,ha⟩ := hdef i j x hx
        obtain ⟨hy,hb⟩ := hdef i j y hy
        exact pair_space (hf x hx).1 (hf y hy).1 (hp x hx y hy) ha hb
  refine le_trans (le_trans (card_le_card hsub) card_biUnion_le)
    (le_trans (sum_le_sum (fun i _ => rows i)) ?_)
  rw [Finset.sum_add_distrib,mul_add]
  exact Nat.add_le_add (harmonic V V) (harmonic (2*X/u) V)

/-- Uniform in the intercept. A family of solutions lies on one line
    a+b=c or b-a=c. Only the interval for a and the size of the rectangles
    enter the bound. -/
theorem slices (hu : 0 < u) (hh : 0 < H)
    (hf : ∀ x ∈ F, Sol x ∧ L ≤ D x.1 ∧ D x.1 ≤ L+X ∧ x.1.card*x.2.card ≤ H)
    (hp : ∀ x ∈ F, ∀ y ∈ F, Parallel x y) :
    let V := H*(u+1)
    F.card ≤ (Nat.log 2 V + 1)*(V+2*X/u) := by
  classical
  let V := H*(u+1)
  let f (i j : ℕ) := F.filter (PairTag u (i+1) (j+1))
  refine pair_tally (L:=L) (V:=V) f hu
    (fun x hx => ⟨(hf x hx).1,(hf x hx).2.1,(hf x hx).2.2.1⟩) hp ?_
    (fun _ _ _ hx => mem_filter.mp hx)
  intro x hx
  have h := hf x hx
  obtain ⟨r,s,hr,hs,hv,ht⟩ := tag_pair h.1 h.2.2.2 hh u
  have hr' : r ≤ V := le_trans (Nat.le_mul_of_pos_right r hs) hv
  have hs' : s ≤ V/r := (Nat.le_div_iff_mul_le hr).mpr (by rw [mul_comm];exact hv)
  refine mem_biUnion.mpr ⟨r-1,mem_range.mpr (by omega),mem_biUnion.mpr
    ⟨s-1,mem_range.mpr ?_,mem_filter.mpr ⟨hx,?_⟩⟩⟩
  · rw [Nat.sub_add_cancel hr];omega
  · rw [Nat.sub_add_cancel hr,Nat.sub_add_cancel hs]; exact ht

theorem card_log (hp : Primes A) (hb : D A ≤ n) : A.card ≤ Nat.log 2 n := by
  apply Nat.le_log_of_pow_le (by decide)
  refine le_trans ?_ hb
  rw [← Finset.prod_const (s := A) 2]
  exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p h => (hp p h).two_le)

def sliceBound (H X : ℕ) :=
  let t := Nat.sqrt (H*(2*X))
  let V := t + 2*H
  (Nat.log 2 V+1)*(V+t)

theorem slice_opt (hh : 0 < H)
    (hf : ∀ x ∈ F, Sol x ∧ L ≤ D x.1 ∧ D x.1 ≤ L+X ∧ x.1.card*x.2.card ≤ H)
    (hp : ∀ x ∈ F, ∀ y ∈ F, Parallel x y) :
    F.card ≤ sliceBound H X := by
  let t := Nat.sqrt (H*(2*X))
  let u := t/H+1
  have hv : H*(u+1) ≤ t+2*H := by
    have ht := Nat.mul_div_le t H
    unfold u
    rw [Nat.mul_succ,Nat.mul_succ]
    omega
  have hu : 0 < u := Nat.succ_pos _
  have hq : 2*X/u ≤ t := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hu).mpr
    apply Nat.lt_of_mul_lt_mul_left (a := H)
    have ht : H*(2*X) < (t+1)*(t+1) := Nat.lt_succ_sqrt _
    have h₁ : t+1 ≤ H*u := Nat.lt_mul_div_succ t hh
    refine lt_of_lt_of_le ht ?_
    rw [mul_left_comm H]
    exact Nat.mul_le_mul_left _ h₁
  exact le_trans (slices hu hh hf hp) (Nat.mul_le_mul
    (Nat.add_le_add_right (Nat.log_mono_right hv) 1) (Nat.add_le_add hv hq))

/-- A square-root (up to logarithms) bound in every interval, uniform in
    the prescribed sum or difference. Product size and interval length
    are separated, and neither side has a prescribed cardinality. -/
theorem uniform_slices {M : ℕ}
    (hf : ∀ x ∈ F, Sol x ∧ L ≤ D x.1 ∧ D x.1 ≤ L+X ∧ D x.1 ≤ M ∧ D x.2 ≤ M)
    (ht : (∀ x ∈ F, (D x.2:ℤ) - D x.1 = z) ∨ (∀ x ∈ F, D x.1+D x.2 = c)) :
    F.card ≤ sliceBound ((Nat.log 2 M + 1)^2) X := by
  refine slice_opt (L:=L) (by positivity) ?_ ?_
  · intro x hx
    obtain ⟨hs,hl,hu,h₁,h₂⟩ := hf x hx
    refine ⟨hs,hl,hu,?_⟩
    rw [sq]
    exact Nat.mul_le_mul (Nat.le_succ_of_le (card_log hs.1 h₁))
      (Nat.le_succ_of_le (card_log hs.2.1 h₂))
  · intro x hx y hy
    exact ht.elim
      (fun h => parallel_gap ((h x hx).trans (h y hy).symm))
      (fun h => parallel_sum ((h x hx).trans (h y hy).symm))

#print axioms uniform_slices
end E307.Shift

