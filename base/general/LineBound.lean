import Packing

open Finset
namespace E307.Shift
variable {A B S T : Bag} {a b d p n m K J u c : ℕ} {w : ℕ → ℕ}
variable {z : ℤ} {X L H : ℕ}


/-- Two members of one residue class in a single length-d bin coincide. -/
theorem bin_eq (_hd : 0 < d) (hn : L ≤ n) (hm : L ≤ m)
    (h : n ≡ m [MOD d]) (he : (n-L)/d = (m-L)/d) : n = m := by
  have hh : n-L ≡ m-L [MOD d] := Nat.ModEq.sub hn hm h (Nat.ModEq.refl L)
  have h₁ := Nat.div_add_mod (n-L) d
  have h₂ := Nat.div_add_mod (m-L) d
  rw [he,show (n-L)%d = (m-L)%d from hh] at h₁
  omega

theorem one_class (hd : 0 < d) (hr : ∀ n ∈ S, L ≤ n ∧ n ≤ L+X)
    (hs : ∀ n ∈ S, ∀ m ∈ S, n ≡ m [MOD d]) :
    S.card ≤ X/d + 1 := by
  rw [← card_range (X/d+1)]
  apply card_le_card_of_injOn (fun n => (n-L)/d)
  · intro n hn
    have h := hr n hn
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro n hn m hm he
    exact bin_eq hd (hr n hn).1 (hr m hm).1 (hs _ hn _ hm) he

theorem div_step (hd : 0 < d) (X : ℕ) :
    X/(d+1)^2 + X/(d+1) ≤ X/d := by
  have h := Nat.div_mul_le_self (X/(d+1)) (d+1)
  rw [Nat.div_div_eq_div_mul,←sq,Nat.mul_succ] at h
  apply (Nat.le_div_iff_mul_le hd).mpr
  have hx := Nat.div_mul_le_self X (d+1)
  rw [Nat.mul_succ] at hx
  rw [add_mul]
  exact le_trans (Nat.add_le_add_right (le_trans (Nat.le_add_right _ _) h) _)
    (by rw [add_comm]; exact hx)

theorem sum_steps (V : ℕ) (f g : ℕ → ℕ) (h : ∀ i < V, f i + g (i+1) ≤ 1 + g i) :
    (∑ i ∈ range V, f i) + g V ≤ V + g 0 := by
  induction V with
  | zero => simp
  | succ k ih =>
    have h' := ih (fun i hi => h i (by omega))
    have h'' := h k (by omega)
    rw [sum_range_succ]
    omega

/-- A flexible elementary packing bound. In the first u boxes, at most
    one integer is allowed. In box i+1 above u they have the same residue
    modulo (i+1)^2. -/
theorem packing {V : ℕ} (hu : 0 < u) (hr : ∀ n ∈ S, L ≤ n ∧ n ≤ L+X)
    (g : ℕ → Bag) (hsub : S ⊆ (range V).biUnion g)
    (hdom : ∀ i, g i ⊆ S)
    (hsmall : ∀ i < u, (g i).card ≤ 1)
    (hbig : ∀ i, u ≤ i → ∀ n ∈ g i, ∀ m ∈ g i, n ≡ m [MOD (i+1)^2]) :
    S.card ≤ V + X/u := by
  let f (i : ℕ) := (g i).card
  let tail (i : ℕ) := X / max u i
  have h : ∀ i < V, f i + tail (i+1) ≤ 1 + tail i := by
    intro i _
    unfold tail f
    rcases lt_or_ge i u with hi | hi
    · rw [max_eq_left (by omega : i+1 ≤ u), max_eq_left hi.le]
      exact Nat.add_le_add_right (hsmall i hi) _
    · rw [max_eq_right (by omega : u ≤ i+1),max_eq_right hi]
      have h₁ := one_class (d := (i+1)^2) (S := g i) (by positivity)
        (fun n hn => hr n (hdom i hn)) (hbig i hi)
      have h₂ := div_step (show 0 < i by omega) X
      omega
  have hsum := sum_steps V f tail h
  have hcard : S.card ≤ ∑ i ∈ range V,f i :=
    le_trans (card_le_card hsub) card_biUnion_le
  rw [show tail 0 = X/u by simp [tail]] at hsum
  omega

theorem uniform_line_bound (hz : z ≠ 0) (hu : 0 < u) (hj : 0 < J)
    (hs : ∀ n ∈ S, L ≤ n ∧ n ≤ L+X ∧ Line z n ∧
      (∑ p ∈ n.primeFactors, n.factorization p) ≤ J) :
    S.card ≤ max (2*J*(u+1)) (2*z.natAbs) + X/u := by
  classical
  let g (i : ℕ) := S.filter (Tag (u+1) (i+1))
  refine packing hu (fun n hn => ⟨(hs n hn).1,(hs n hn).2.1⟩) g ?_
    (fun _ => filter_subset _ _) ?_ ?_
  · intro n hn
    obtain ⟨d,hd,hd',ht⟩ := line_tag (hs n hn).2.2.1 hj (hs n hn).2.2.2 (u+1)
    exact mem_biUnion.mpr ⟨d-1,mem_range.mpr (by omega),
      mem_filter.mpr ⟨hn,by rw [Nat.sub_add_cancel hd]; exact ht⟩⟩
  · intro i hi
    apply card_le_one.mpr
    intro n hn m hm
    obtain ⟨hn,ht⟩ := mem_filter.mp hn
    obtain ⟨hm,hr⟩ := mem_filter.mp hm
    exact (same_tag (hs n hn).2.2.1 (hs m hm).2.2.1 hz ht hr).1 (by omega)
  · intro i hi n hn m hm
    obtain ⟨hn,ht⟩ := mem_filter.mp hn
    obtain ⟨hm,hr⟩ := mem_filter.mp hm
    exact (same_tag (hs n hn).2.2.1 (hs m hm).2.2.1 hz ht hr).2

/-- Interval count for arbitrary nonzero signed shifts, including nonsquarefree
    inputs without p^p factors. No condition on z relative to the interval. -/
theorem line_bound (hz : z ≠ 0) (hu : 0 < u)
    (hs : ∀ n ∈ S, L ≤ n ∧ n ≤ L+X ∧ Line z n) :
    S.card ≤ max (2*(Nat.log 2 (L+X)+1)*(u+1)) (2*z.natAbs) + X/u := by
  refine uniform_line_bound (L:=L) hz hu (Nat.succ_pos _) ?_
  intro n hn
  have h := hs _ hn
  exact ⟨h.1,h.2.1,h.2.2,Nat.le_succ_of_le (exp_budget h.2.2.1 h.2.1)⟩

#print axioms line_bound
end E307.Shift

