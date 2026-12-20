import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Limit inequalities in the real-and-congruence argument at total weight 12.
   The symbols p and y refer to prefix weights, not prime numbers.
   The real approximation, off-diagonal estimate, and passage to limits are external. -/
noncomputable section
namespace E307.Range12

def Low (S d m n l : ℝ) : Prop :=
  (S+2)/3-(m+n)/4 ≤ l ∧ 4+2*d-3*m/2 ≤ l ∧ 4-2*d-3*n/2 ≤ l

def Fits (S d m n t y w : ℝ) : Prop :=
  ∃ l, Low S d m n l ∧ l+w ≤ S/2-1 ∧ l ≤ t+y ∧ t ≤ S/2-1

def Moves (p d x r t y : ℝ) : Prop :=
  Fits (12-p) d x r t y (1/2) ∨
  (x=r ∧ Fits (12-p-r) (r-d) r r t y (1/2)) ∨
  Fits 12 (d-p) x 0 t y (1/2)

variable {h g p y x r q d u v t S m n z w : ℝ}

/-- A mesh in the available prefix gives a point meeting all four conditions. -/
lemma obtain_point (hf : Fits S d m n t y w) (hy : 0 ≤ y)
    (mesh : ∀ a : ℝ, 0 ≤ a → a ≤ y → ∃ b : ℝ, a ≤ b ∧ b ≤ a+w ∧ b ≤ y) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ y ∧ Low S d m n (t+b) ∧ t+b ≤ S/2-1 := by
  rcases hf with ⟨l,⟨i,j,k⟩,j1,j2,j3⟩
  by_cases hl : l ≤ t
  · exact ⟨0, le_rfl, hy, ⟨by linarith,by linarith,by linarith⟩,by linarith⟩
  obtain ⟨b,hb,hb',hq⟩ := mesh (l-t) (by linarith) (by linarith)
  exact ⟨b,by linarith,hq,⟨by linarith,by linarith,by linarith⟩,by linarith⟩

lemma wide (hw : Low S d m n (S/2-1-g)) (hg : 0 ≤ g) (hs : 2 ≤ S) (hu : S ≤ 12) :
    Fits S d m n 0 12 g :=
  ⟨_,hw,by linarith,by linarith,by linarith⟩

set_option maxHeartbeats 1200000 in
lemma easy (hg : 0 ≤ g) (hh : 0 ≤ h) (hp : 0 ≤ p)
    (hr : r = h+p) (hrx : r ≤ x) (hx : x ≤ 2)
    (hd : 0 ≤ d) (hdx : d ≤ x) (hm : x=r ∨ r+d ≤ x)
    (hside : g ≤ h ∨ 1/2 ≤ h) (hcond : 6*g ≤ 2+h+r) :
    Fits (12-p) d x r 0 12 g ∨ (x=r ∧ Fits (12-p-r) (r-d) r r 0 12 g) := by
  have g1 : g ≤ 1 := by linarith
  have gap : 2*g ≤ 2+h-r/2 := by rcases hside with s|s <;> linarith
  have i : (12-p+2)/3-(x+r)/4 ≤ (12-p)/2-1-g := by linarith
  have k : 4-2*d-3*r/2 ≤ (12-p)/2-1-g := by linarith
  by_cases j : 4+2*d-3*x/2 ≤ (12-p)/2-1-g
  · exact Or.inl (wide ⟨i,j,k⟩ hg (by linarith) (by linarith))
  have xr : x=r := by
    rcases hm with h|h
    · exact h
    · rcases hside with s|s <;> exfalso <;> linarith
  right
  refine ⟨xr,wide ?_ hg (by linarith) (by linarith)⟩
  unfold Low
  constructor
  · linarith
  constructor <;> linarith

lemma shift (hf : Fits S d m n 0 12 (1/2)) (ht : t ≤ S/2-1)
    (hy : S/2-1 ≤ t+y) : Fits S d m n t y (1/2) := by
  obtain ⟨l,hl,h,_,_⟩ := hf
  exact ⟨l,hl,h,by linarith,ht⟩

set_option maxHeartbeats 1200000 in
lemma broad (hh : 8/13 ≤ h) (_hh' : h ≤ 3/2) (hp : 0 ≤ p)
    (hp' : p ≤ 1/2) (hr : r = h+p) (hrx : r ≤ x) (hx : x ≤ 2)
    (hd : 0 ≤ d) (hdx : d ≤ x) (hm : x=r ∨ r+d ≤ x)
    (ht : t ≤ 19/4) (hy : 9/2 ≤ t+y) (hhp : h-3*p ≤ 1) :
    Moves p d x r t y := by
  have a : 4+2*d-3*x/2 ≤ 4+r/2 := by rcases hm with h|h <;> linarith
  by_cases hcase : h+2*p ≤ 1 ∨ d ≤ p-1/4
  · left
    refine ⟨9/2-p/2,⟨?_,?_,?_⟩,?_,?_,?_⟩
    · linarith
    · rcases hcase with h|h <;> linarith
    all_goals linarith
  have j1 : 1 < h+2*p := lt_of_not_ge (fun he => hcase (.inl he))
  have j2 : p-1/4 < d := lt_of_not_ge (fun he => hcase (.inr he))
  right;right
  refine ⟨9/2,⟨?_,?_,?_⟩,?_,?_,?_⟩ <;> linarith

set_option maxHeartbeats 1200000 in
lemma high (hh : 8/13 ≤ h) (hh' : h ≤ 3/2) (hp : 0 ≤ p)
    (hp' : p ≤ 1/2) (hr : r = h+p) (hrx : r ≤ x) (hx : x ≤ 2)
    (hd : 0 ≤ d) (hdx : d ≤ x) (hm : x=r ∨ r+d ≤ x)
    (ht : t ≤ 4) (hy : 5 ≤ t+y) : Moves p d x r t y := by
  by_cases hcase : h+2*p ≤ 2
  · have c := easy (g := 1/2) (by norm_num) (by linarith) hp hr hrx hx hd hdx hm
      (Or.inr (by linarith)) (by linarith)
    rcases c with c|⟨hc,c⟩
    · exact Or.inl (shift c (by linarith) (by linarith))
    · exact Or.inr (Or.inl ⟨hc,shift c (by linarith) (by linarith)⟩)
  exact broad hh hh' hp hp' hr hrx hx hd hdx hm (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 1600000 in
lemma narrow (hh : 8/13 ≤ h) (hg : 7/13 ≤ g) (hp : 0 ≤ p)
    (hp' : p ≤ 1/2) (hr : r = h+p) (hrx : r ≤ x) (hx : x ≤ 2)
    (hd : 0 ≤ d) (hdx : d ≤ x) (hm : x=r ∨ r+d ≤ x)
    (hy : h ≤ y) (hlink : 2+2*g ≤ 5*h) (ht : 3*(y+g) ≤ t) (hy' : t+y ≤ 9/2) :
    Fits (12-p) d x r 0 12 g ∨ Moves p d x r t y := by
  have h1 : h ≤ 3/4 := by linarith
  have g1 : g ≤ 7/10 := by linarith
  have h2 : 4*h+3*g ≤ t+y := by linarith
  have i : (12-p+2)/3-(x+r)/4 ≤ (12-p)/2-1-g := by linarith
  have k : 4-2*d-3*r/2 ≤ (12-p)/2-1-g := by linarith
  by_cases j : 4+2*d-3*x/2 ≤ (12-p)/2-1-g
  · exact Or.inl (wide ⟨i,j,k⟩ (by linarith) (by linarith) (by linarith))
  have xr : x=r := by rcases hm with h|h; exact h; exfalso; linarith
  have hp0 : 1-g-h/2 < p := by linarith
  have l : (12-p-r+2)/3-(r+r)/4 ≤ t+y := by linarith
  refine Or.inr (Or.inr (Or.inl ⟨xr, (12-p-r+2)/3-(r+r)/4,⟨le_rfl,?_,?_⟩,?_,l,?_⟩))
  all_goals linarith

/- Numerical choices after both mesh estimates failed and the earlier gap
    has a prefix of weight at most 1/2. The full-prefix case uses (2). -/
set_option maxHeartbeats 1800000 in
theorem last_ranges (hg : 1/2 ≤ g) (hh : 1/2 ≤ h) (hp : 0 ≤ p)
    (hp' : p ≤ 1/2) (hr : r = h+p) (hrx : r ≤ x) (hx : x ≤ 2)
    (hd : 0 ≤ d) (hdx : d ≤ x) (hm : x=r ∨ r+d ≤ x)
    (hf : 2+h+r ≤ 6*g) (hf' : 2+g+q ≤ 6*h)
    (hy : h ≤ y) (hq : q=y+g) (hq' : q ≤ 2)
    (hu : 2*q ≤ u) (hu' : u ≤ 4)
    (hv : 3*q ≤ v) (hv' : v ≤ q+u) :
    Fits 12 h q q (y+u) 0 0 ∨ Fits (12-p) d x r 0 12 g ∨
      Moves p d x r u y ∨ Moves p d x r v y := by
  have h0 : 8/13 ≤ h := by linarith
  have g0 : 7/13 ≤ g := by linarith
  have h1 : h ≤ 3/2 := by linarith
  by_cases hcase : y ≤ 1
  · by_cases htop : 14/3-q/2 ≤ y+u
    · exact Or.inl ⟨y+u,⟨by linarith,by linarith,by linarith⟩,
        by linarith,by linarith,by linarith⟩
    have v1 : v ≤ 19/4 := by linarith
    by_cases hvy : 9/2 ≤ v+y
    · exact .inr (.inr (.inr (broad h0 h1 hp hp' hr hrx hx hd hdx hm v1 hvy (by linarith))))
    have zz := narrow (g:=g) (t:=v) h0 g0 hp hp' hr hrx hx hd hdx hm hy
      (by linarith) (by linarith) (by linarith)
    rcases zz with zz|zz
    · exact .inr (.inl zz)
    · exact .inr (.inr (.inr zz))
  by_cases htop : y+u ≤ 5
  · exact Or.inl ⟨y+u,⟨by linarith,by linarith,by linarith⟩,
      by linarith,by linarith,by linarith⟩
  exact .inr (.inr (.inl (high h0 h1 hp hp' hr hrx hx hd hdx hm hu' (by linarith))))

/-- One large prime and the archimedean restriction from a prefix. -/
lemma one_prime {a : ℝ} (hy : 1/2 ≤ y) (hq : y+1/2 ≤ q) (ha : y+1/2 ≤ a) :
    12-a+max 0 (2*y-min a q)+max 0 (a-2*y) ≤ 11 := by
  rcases min_choice a q with e|e <;>
    rcases max_choice 0 (2*y-min a q) with f|f <;>
    rcases max_choice 0 (a-2*y) with i|i <;> linarith

#print axioms easy
#print axioms last_ranges
#print axioms one_prime
end E307.Range12
