import SquareBound
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Intervals
open Finset
namespace E307.PS


/-! Count coincidences modulo variable squares. We may drop coprimality in an upper bound. -/

variable {R J Y W : ℕ} {s : Finset Bag} {ds : Finset ℕ}

theorem cover_count {ι κ : Type} [DecidableEq ι] {s : Finset ι} {t : Finset κ}
    {f : κ → Finset ι} {M : ℕ}
    (cover : ∀ x ∈ s, ∃ k ∈ t, x ∈ f k) (bound : ∀ k ∈ t, (f k).card ≤ M) :
    s.card ≤ t.card * M := by
  have h : s ⊆ t.biUnion f := fun x hx => mem_biUnion.mpr (cover x hx)
  exact (card_le_card h).trans (card_biUnion_le.trans
    ((sum_le_sum bound).trans (by simp)))

noncomputable def signedRange (b : ℕ) : Finset ℤ := (Icc (-(b:ℤ)) b).erase 0

theorem signed_card (b : ℕ) : (signedRange b).card = 2*b := by
  have he : (0:ℤ) ∈ Icc (-(b:ℤ)) b := mem_Icc.mpr ⟨by omega,by omega⟩
  have hh := card_erase_add_one he
  rw [Int.card_Icc] at hh
  unfold signedRange
  omega

def events (s : Finset Bag) (d : ℕ) : Finset (Bag × Bag) :=
  (s ×ˢ s).filter fun z => (d:ℤ)^2 ∣ det z.1 z.2

abbrev Event := Σ _ : ℕ, Bag × Bag

def slice (f : Finset Event) (m : ℤ) : Finset Event :=
  f.filter fun z => z.2.1 ≠ z.2.2 ∧ det z.2.1 z.2.2 = m*(z.1:ℤ)^2

theorem slice_bound (hs : Sample s Y) (hy : Y ≤ 2^J)
    (hr : 3 ≤ R) (hr' : R ≤ 2^J) (hu : Y ≤ R^2)
    {m : ℤ} (hm : m ≠ 0) :
    (slice (ds.sigma (events s)) m).card ≤ 1604*J^4*R*Y := by
  let f := slice (ds.sigma (events s)) m
  let g : Event → Bag × Bag := fun z => z.2
  have hinj : Set.InjOn g f := by
    rintro ⟨d,x⟩ hx ⟨e,y⟩ hy' h
    change x = y at h
    subst y
    have hx' : det x.1 x.2 = m*(d:ℤ)^2 := (mem_filter.mp hx).2.2
    have hy'' : det x.1 x.2 = m*(e:ℤ)^2 := (mem_filter.mp hy').2.2
    have hh := mul_left_cancel₀ hm (hx'.symm.trans hy'')
    have hd : d^2 = e^2 := by exact_mod_cast hh
    rw [Nat.pow_left_inj (by decide : 2 ≠ 0)] at hd
    rw [hd]
  rw [← card_image_of_injOn hinj]
  apply fixed_quotient (m := m) hs hy hr hr' hu
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp (mem_sigma.mp (mem_filter.mp hz).1).2).1
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact ⟨(mem_filter.mp hz).2.1,z.1,(mem_filter.mp hz).2.2⟩

theorem event_quotient (hs : Sample s Y) (hy : Y ≤ 2^J)
    (hw : 0 < W) (hd : ∀ d ∈ ds, W ≤ d)
    {z : Event} (hz : z ∈ ds.sigma (events s)) (hne : z.2.1 ≠ z.2.2) :
    ∃ m ∈ signedRange (J*Y^2/W^2), z ∈ slice (ds.sigma (events s)) m := by
  obtain ⟨hz₁,hz₂⟩ := mem_sigma.mp hz
  obtain ⟨hz₃,hz₄⟩ := mem_filter.mp hz₂
  obtain ⟨ha,hb⟩ := mem_product.mp hz₃
  obtain ⟨hA,hA'⟩ := hs _ ha
  obtain ⟨hB,hB'⟩ := hs _ hb
  obtain ⟨m,hm⟩ := hz₄
  rw [mul_comm] at hm
  have hm' : m ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hm
    exact det_ne hA hB hne hm
  have hh := det_le hA hB hA' hB' (card_pow hA (hA'.trans hy)) (card_pow hB (hB'.trans hy))
  rw [hm,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at hh
  have hi : m.natAbs ≤ J*Y^2/W^2 := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < W^2)).mpr
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hd _ hz₁) _)).trans hh
  exact ⟨m,mem_erase.mpr ⟨hm',mem_Icc.mpr ⟨by omega,by omega⟩⟩,mem_filter.mpr ⟨hz,hne,hm⟩⟩

/-- Explicit version of the variable-square collision estimate. -/
theorem energy_bound (hs : Sample s Y) (hy : Y ≤ 2^J)
    (hr : 3 ≤ R) (hr' : R ≤ 2^J) (hu : Y ≤ R^2)
    (hw : 0 < W) (hd : ∀ d ∈ ds, W ≤ d) :
    ∑ d ∈ ds, (events s d).card ≤
    ds.card * Y + 2*(J*Y^2/W^2)*(1604*J^4*R*Y) := by
  let f := ds.sigma (events s)
  rw [← card_sigma]
  have hh : (f.filter (fun z => z.2.1=z.2.2)).card ≤ ds.card * Y := by
    apply le_trans _ (Nat.mul_le_mul_left ds.card (card_small hs))
    rw [← card_product]
    apply card_le_card_of_injOn (fun z => (z.1,z.2.1))
    · intro z hz
      obtain ⟨a,b⟩ := mem_sigma.mp (mem_filter.mp hz).1
      exact mem_product.mpr ⟨a,(mem_product.mp (mem_filter.mp b).1).1⟩
    · rintro ⟨d,x,y⟩ hx ⟨e,u,v⟩ hu' he
      have h₁ : x = y := (mem_filter.mp hx).2
      have h₂ : u = v := (mem_filter.mp hu').2
      change (d,x) = (e,u) at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      rw [← h₁,← h₂]
  have htail : (f.filter fun z => ¬ z.2.1=z.2.2).card ≤
      (signedRange (J*Y^2/W^2)).card * (1604*J^4*R*Y) := by
    apply cover_count (f := slice f)
    · intro z hz
      exact event_quotient hs hy hw hd (mem_filter.mp hz).1 (mem_filter.mp hz).2
    · exact fun m hm => slice_bound hs hy hr hr' hu (mem_erase.mp hm).1
  rw [signed_card] at htail
  rw [← card_filter_add_card_filter_not (s := f) (fun z => z.2.1=z.2.2)]
  exact Nat.add_le_add hh htail

#print axioms energy_bound
end E307.PS

