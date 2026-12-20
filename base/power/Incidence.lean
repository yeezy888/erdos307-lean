import Energy
import Mathlib.Data.ZMod.Basic
open Finset
namespace E307.PS


/-! Cauchy--Schwarz twice, with no assumption of uniform distribution. -/
variable {ι κ : Type} [DecidableEq κ] [Fintype κ]

def matched (s t : Finset ι) (f g : ι → κ) :=
  (s ×ˢ t).filter fun z => f z.1 = g z.2

theorem sum_bools {α : Type} (p : α → Prop) [DecidablePred p] (s : Finset α) :
    (∑ x ∈ s, if p x then (1:ℕ) else 0) = (s.filter p).card := by
  simpa only [Nat.cast_id] using (sum_boole (R:=ℕ) p s)

theorem match_count (s t : Finset ι) (f g : ι → κ) :
    (matched s t f g).card =
      ∑ i, (s.filter fun x => f x = i).card * (t.filter fun x => g x = i).card := by
  unfold matched
  rw [← sum_bools,sum_product]
  have he (x : ι) : (∑ y ∈ t, if f x = g y then (1:ℕ) else 0) =
      (t.filter fun y => g y = f x).card := by
    rw [← sum_bools]
    exact sum_congr rfl fun y _ => by simp [eq_comm]
  simp only [he]
  symm
  have hf (i : κ) := sum_bools (fun x => f x = i) s
  simp only [← hf,sum_mul, ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  simp

theorem matched_sq (s t : Finset ι) (f g : ι → κ) :
    (matched s t f g).card^2 ≤ (matched s s f f).card * (matched t t g g).card := by
  rw [match_count,match_count,match_count]
  simp only [← sq]
  exact sum_mul_sq_le_sq_mul_sq univ _ _

def residue (d : ℕ) (A : Bag) : ZMod (d^2) := (N A : ZMod (d^2)) * (D A : ZMod (d^2))⁻¹
def allowed (s : Finset Bag) (d : ℕ) := s.filter fun A => (D A).Coprime d

theorem res_mul {A : Bag} {d : ℕ} (h : (D A).Coprime d) :
    residue d A * (D A : ZMod (d^2)) = N A := by
  rw [residue,mul_assoc,ZMod.inv_mul_of_unit _
    ((ZMod.isUnit_iff_coprime _ _).mpr (h.pow_right 2)),mul_one]

theorem same_residue {d : ℕ} {A B : Bag}
    (ha : (D A).Coprime d) (hb : (D B).Coprime d)
    (h : residue d A = residue d B) : (d:ℤ)^2 ∣ det A B := by
  rw [← Nat.cast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold det
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  rw [← res_mul ha,← res_mul hb,h]
  ring

def incidence (s t : Finset Bag) (d : ℕ) (c : ZMod (d^2)) :=
  matched (allowed s d) (allowed t d) (residue d) (fun B => c-residue d B)

theorem incidence_bound (s t : Finset Bag) (d : ℕ) (hd : 0 < d) (c : ZMod (d^2)) :
    (incidence s t d c).card^2 ≤ (events s d).card * (events t d).card := by
  letI : NeZero (d^2) := ⟨(by positivity)⟩
  have hh (u : Finset Bag) (f : Bag → ZMod (d^2))
      (he : ∀ A B, f A = f B → residue d A = residue d B) :
      (matched (allowed u d) (allowed u d) f f).card ≤ (events u d).card := by
    apply card_le_card
    intro z hz
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
    obtain ⟨ha,hb⟩ := mem_product.mp h₁
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,same_residue ha' hb' (he _ _ h₂)⟩
  exact (matched_sq _ _ _ _).trans (Nat.mul_le_mul
    (hh s _ (fun _ _ h => h)) (hh t (fun B => c-residue d B) (fun _ _ h => sub_right_inj.mp h)))

def allInc (s t : Finset Bag) (ds : Finset ℕ) (c : ∀ d : ℕ, ZMod (d^2)) :=
  ds.sigma (fun d => incidence s t d (c d))

theorem joint_bound {ds : Finset ℕ} (s t : Finset Bag) (hd : ∀ d ∈ ds, 0 < d)
    (c : ∀ d : ℕ, ZMod (d^2)) :
    (allInc s t ds c).card^2 ≤
      (∑ d ∈ ds, (events s d).card) * ∑ d ∈ ds, (events t d).card := by
  rw [allInc,card_sigma]
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul ds (fun _ _ => Nat.zero_le _)
    (fun _ _ => Nat.zero_le _) (fun d h => incidence_bound s t d (hd d h) (c d))

#print axioms joint_bound
end E307.PS

