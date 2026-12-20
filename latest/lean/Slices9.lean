import Weights9

/-! Candidate rows, full and partial prefix choices at total weight 9.
The second tag in Choice uses a lower bound on B minus the chosen divisor.
-/
open Finset
noncomputable section
namespace E307.Tail9

def energy (a m z : ℝ) := max (a+z) (5*a/2-z-m/2)

def Win (e S d m n z : ℝ) : Prop :=
  S+4-m-n ≤ 4*z ∧ 2*z ≤ S-2+4*e ∧ 8+3*d ≤ S+2*m+2*e ∧ 8-3*d ≤ S+2*n+2*e

def Fit (S d m n g : ℝ) : Prop :=
  8+4*g ≤ S+m+n ∧ 8+3*d ≤ S+2*m ∧ 8-3*d ≤ S+2*n

def Row (w : Weight) (A : Bag) (S d m n : ℝ) : Prop :=
  ∃ V ⊆ A, ∃ U ⊆ A, Disjoint V U ∧ wt w V + wt w U = S ∧
    wt w V - wt w U = d ∧ floorOn w V m ∧ floorOn w U n

def Choice (w : Weight) (A B : Bag) (e : ℝ) : Prop :=
  ∃ V ⊆ A, ∃ U ⊆ A, ∃ D ⊆ B, Disjoint V U ∧
    ∃ m n, ((floorOn w V m ∧ floorOn w U n) ∨ (m=n ∧ floorOn w (B \ D) m)) ∧
      energy (wt w V) m (wt w D) + energy (wt w U) n (wt w D) ≤ 2*(wt w V+wt w U)-2+4*e

def Gate (w : Weight) (A B : Bag) (e : ℝ) : Prop :=
  ∃ D ⊆ B, ∃ i ∈ A, 1/2 ≤ wt w D+2*e ∧ wt w D+1/2 ≤ w i+2*e ∧ floorOn w (B \ D) (wt w D+1/2-2*e)

structure Params where
  h : ℝ
  r : ℝ
  P : ℝ
  x : ℝ
  d : ℝ
  u : ℝ

structure Facts (a : Params) (e : ℝ) : Prop where
  h0 : 0 < a.h
  p0 : 0 ≤ a.P
  sum : a.r = a.P + a.h
  cap : a.r ≤ 2+e
  four : 1/4 < a.h → 5*a.r ≤ 9+a.h
  u0 : 0 ≤ a.u
  u1 : a.u ≤ a.h
  d0 : 0 ≤ a.d
  d1 : a.d ≤ a.r
  x0 : a.r ≤ a.x
  x1 : a.x ≤ 2+e
  swap : a.x=a.r ∨ a.r+a.d ≤ a.x

structure Bound (w : Weight) (A : Bag) (e : ℝ) (p : ℕ) (a : Params) : Prop where
  facts : Facts a e
  side : Side w A e
  mesh : Mesh w A a.h
  mem : p ∈ A
  peak : jump w A p = a.h
  r : w p = a.r
  pref : wt w (before A p) = a.P
  has : ∃ i ∈ A, w i = a.x
  full : Row w A 9 a.u 0 0
  tail : Row w A (9-a.P) a.d a.x a.r
  remove : Row w A (9-a.P-a.x) (a.x-a.d) a.r a.r
  back : Row w A 9 (a.d-a.P) a.x 0
  shift : Row w A (9-a.x) (a.x-a.d-a.P) a.r 0

variable {A B U V D : Bag} {w : Weight} {S m n e g h d z f v t : ℝ} {p q : ℕ} {a b : Params}

lemma bare (hA : Side w A e) (hs : U ⊆ A) : floorOn w U 0 :=
  ⟨le_rfl,fun _ hi => (hA.pos _ (hs hi)).le⟩

lemma Bound.mkOfSide (hA : Side w A e) (he : e ≤ 1/100) :
    ∃ p a, Bound w A e p a := by
  obtain ⟨h,ha⟩ := hA.mesh
  obtain ⟨p,hp,hp'⟩ := ha.witness
  let T := A \ before A p
  have ht : T ⊆ A := sdiff_subset
  have t0 : wt w T + wt w (before A p) = 9 := (wt_sub w (before0 A p)).trans hA.total
  have hp2 := ha.small hA he hp hp'
  have hp0 := ha.positive hA
  have hp1 : w p = wt w (before A p) + h := by unfold jump at hp';linarith
  obtain ⟨L,M,u,full⟩ := partition hA (Subset.rfl : A ⊆ A)
  obtain ⟨U,V,d,pa⟩ := partition hA ht
  obtain ⟨i,hi,fl,hri,hi2,_,casei⟩ :=
    part_min hA he hp (show T = _ from rfl) (by linarith) pa
  have ua := pa.small.trans ht
  have va := pa.sub.trans ht
  have hv : wt w V + wt w U = 9-wt w (before A p) := by linarith [pa.left]
  have hv' : wt w V - wt w U = d := pa.right
  have hv1 := wt_erase w hi
  have lt := tailFloor hA hp
  have f0 := bare hA (sdiff_subset : A \ V ⊆ A)
  have vu := wt_sub w va
  have hd : Disjoint V (A \ V) := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  refine ⟨p,⟨h,w p,wt w (before A p),w i,d,u⟩,
    ⟨hp0,wt_nonneg hA (before0 A p),hp1,hp2,four_bound hA he hp ha hp',
      full.nonneg,full.mesh_bound hp0.le ha.upper (wt_nonneg hA full.small),
      pa.nonneg,pa.mesh_bound (hA.pos p hp).le (tailGap hp' ha) (wt_nonneg hA ua),
      hri,hi2,casei⟩,hA,ha,hp,hp',rfl,rfl,⟨i,va hi,rfl⟩,?_,?_,?_,?_,?_⟩
  · exact ⟨M,full.sub,L,full.small,full.dis.symm,by linarith [full.left,hA.total],
      full.right,bare hA full.sub,bare hA full.small⟩
  · exact ⟨V,va,U,ua,pa.dis.symm,hv,hv',fl,lt.sub pa.small⟩
  · exact ⟨U,ua,V.erase i,(erase_subset i V).trans va,pa.dis.mono_right (erase_subset i V),
      by dsimp;linarith,by dsimp;linarith,lt.sub pa.small,lt.sub ((erase_subset i V).trans pa.sub)⟩
  · exact ⟨V,va,A \ V,sdiff_subset,hd,by linarith [hA.total],by dsimp;linarith [hA.total],fl,f0⟩

  · have hi' : i ∈ A \ U := mem_sdiff.mpr ⟨va hi,fun h => disjoint_left.mp pa.dis h hi⟩
    have hE := wt_erase w hi'
    have h0 := wt_sub w ua
    have he' : (A \ U).erase i ⊆ A := (erase_subset _ _).trans sdiff_subset
    have hd' : Disjoint U (A \ U) := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
    exact ⟨U,ua,(A \ U).erase i,he',hd'.mono_right (erase_subset i _),
      by dsimp;linarith [hA.total],by dsimp;linarith [hA.total],lt.sub pa.small,bare hA he'⟩

lemma Win.energy_bound {i j : ℝ} (hz : Win e S d m n z)
    (he : 0 ≤ e) (hs : i+j=S) (hd : i-j=d) :
    energy i m z + energy j n z ≤ 2*(i+j)-2+4*e := by
  obtain ⟨l,u,t₁,t₂⟩ := hz
  unfold energy
  rcases max_choice (i+z) (5*i/2-z-m/2) with x|x <;>
    rcases max_choice (j+z) (5*j/2-z-n/2) with y|y <;>
    rw [x,y] <;> linarith

lemma Row.fixed (ha : Row w A S d m n) (he : 0 ≤ e) (hd : D ⊆ B)
    (hz : Win e S d m n (wt w D)) : Choice w A B e := by
  obtain ⟨V,hv,U,hu,hd',hs,hm,h1,h2⟩ := ha
  exact ⟨V,hv,U,hu,D,hd,hd',m,n,Or.inl ⟨h1,h2⟩,hz.energy_bound he hs hm⟩

lemma Row.tag (ha : Row w A S d m n) (he : 0 ≤ e) (hd : D ⊆ B)
    (hf : floorOn w (B \ D) f) (hz : Win e S d f f (wt w D)) : Choice w A B e := by
  obtain ⟨V,hv,U,hu,hd',hs,hm,_,_⟩ := ha
  exact ⟨V,hv,U,hu,D,hd,hd',f,f,Or.inr ⟨rfl,hf⟩,hz.energy_bound he hs hm⟩

lemma Row.grid (ha : Row w A S d m n) (he : 0 ≤ e)
    (hb : Side w B e) (hg : Mesh w B g)
    (ht : 0 ≤ S+4-m-n) (hu : S+4-m-n ≤ 36)
    (hfit : Fit S d m n g) : Choice w A B e := by
  obtain ⟨D,hD,hl,hh⟩ := hg.cover hb ((S+4-m-n)/4) (by linarith) (by linarith)
  obtain ⟨i,j,k⟩ := hfit
  exact ha.fixed he hD ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma Row.whole (ha : Row w A S d m n) (he : 0 ≤ e) (hb : Bound w B e q b)
    (hd : D ⊆ B \ before B q) (hz : Win e S d b.r b.r (b.P+wt w D)) :
    Choice w A B e := by
  have dd : Disjoint (before B q) D := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hd hy)).2 hx
  have hv : wt w (before B q ∪ D) = b.P+wt w D := (sum_union dd).trans (by rw [← hb.pref];rfl)
  have hf := tailFloor hb.side hb.mem
  rw [hb.r] at hf
  refine ha.tag he (union_subset (before0 B q) (hd.trans sdiff_subset)) (hf.sub ?_) (by rwa [hv])
  intro i hi
  obtain ⟨hi,h1⟩ := mem_sdiff.mp hi
  exact mem_sdiff.mpr ⟨hi,fun hx => h1 (mem_union.mpr (Or.inl hx))⟩

lemma Bound.prefix_mod (ha : Bound w A e p a) (he : 0 ≤ e)
    (hb : Bound w B e q b) (hz : Win e 9 a.u b.r b.r (b.P+b.r)) : Choice w A B e := by
  have hd : {q} ⊆ B \ before B q := singleton_subset_iff.mpr (by simp [before,hb.mem])
  exact ha.full.whole he hb hd (by rwa [wt_single,hb.r])

lemma Bound.gate_from (ha : Bound w A e p a) (hb : Bound w B e q b)
    (he : e ≤ 1/100) (hp : 1/2 ≤ b.P+2*e) (hh : 1/2 ≤ b.h+2*e) (hx : b.P+1/2 ≤ a.x+2*e) : Gate w A B e := by
  obtain ⟨i,hi,he⟩ := ha.has
  have hf := tailFloor hb.side hb.mem
  rw [hb.r] at hf
  refine ⟨before B q,before0 B q,i,hi,by rwa [hb.pref],by rwa [hb.pref,he],?_⟩
  rw [hb.pref]
  exact ⟨by linarith,fun j hj => by linarith [hf.2 j hj,hb.facts.sum]⟩

end E307.Tail9

