import AffineCount
open Finset
namespace E307.PS.Gate

variable {x y : Bag × Bag} {A B C P Q S : Bag} {p q d H T J : ℕ} {F : Finset (Bag × Bag)}

variable {n a b u v r s L X g y₀ z₀ : ℕ} {i j : ℤ}

/-! The function δ agrees with the arithmetic derivative on squarefree n.
    The root interval includes zero. -/
def δ (n : ℕ) := N n.primeFactors

def Repeated (L n : ℕ) : Prop :=
  Squarefree n ∧ ∃ y z : ℕ, z < y ∧ y^2 ≤ 2*L*n ∧ n ∣ (y+z)*(y-z) ∧
    (n:ℤ) ∣ (y:ℤ)^2 - δ n

theorem factors_prime (n : ℕ) : Primes n.primeFactors :=
  fun _ h => (Nat.mem_primeFactors.mp h).1

theorem factor_decomp (hn : Squarefree n) : D n.primeFactors = n :=
  Nat.prod_primeFactors_of_squarefree hn

theorem derivative_coprime (hn : Squarefree n) : n.Coprime (δ n) := by
  have h := reduced (factors_prime n)
  rwa [factor_decomp hn] at h

theorem derivative_product (hn : Squarefree (a*b)) :
    δ (a*b) = δ a * b + δ b * a := by
  have hc := Nat.coprime_of_squarefree_mul hn
  obtain ⟨ha,hb⟩ := (Nat.squarefree_mul hc).mp hn
  have he : (a*b).primeFactors \ a.primeFactors = b.primeFactors := by
    rw [Nat.primeFactors_mul ha.ne_zero hb.ne_zero]
    have hd := (Nat.disjoint_primeFactors ha.ne_zero hb.ne_zero).mpr hc
    ext i
    rw [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun h =>
      ⟨Or.inr h,fun h' => disjoint_left.mp hd h' h⟩⟩
  have hs : a.primeFactors ⊆ (a*b).primeFactors := by
    rw [Nat.primeFactors_mul ha.ne_zero hb.ne_zero];exact subset_union_left
  unfold δ
  rw [n_union (factors_prime _) hs,he,factor_decomp ha,factor_decomp hb]

theorem root_odd (hn : Squarefree n) (he : 2 ∣ n)
    (hd : (n:ℤ) ∣ (y₀:ℤ)^2 - δ n) : Odd y₀ := by
  have h := Nat.coprime_two_left.mp ((derivative_coprime hn).of_dvd_left he)
  have hy := dvd_trans (show (2:ℤ) ∣ (n:ℤ) by exact_mod_cast he) hd
  apply Nat.not_even_iff_odd.mp
  intro hh
  have h₁ : (2:ℤ) ∣ (y₀:ℤ)^2 :=
    dvd_pow (by exact_mod_cast (even_iff_two_dvd.mp hh)) (by decide)
  have h₂ := dvd_sub h₁ hy
  rw [sub_sub_cancel] at h₂
  exact Nat.not_even_iff_odd.mpr h (even_iff_two_dvd.mpr (by exact_mod_cast h₂))

/-- Clear the parity issue before assigning the primes dividing n to two sides.
    The common coefficient g is 1 or 4, and is a unit modulo n. -/
theorem normalize_roots (hn : Squarefree n) (hz : z₀ < y₀)
    (he : n ∣ (y₀+z₀)*(y₀-z₀)) (hd : (n:ℤ) ∣ (y₀:ℤ)^2 - δ n) :
    ∃ g u v : ℕ, 0 < g ∧ g ≤ 4 ∧ g.Coprime n ∧ 0 < u ∧ 0 < v ∧
      n ∣ u*v ∧ (u+v)^2 = g*y₀^2 := by
  by_cases he' : 2 ∣ n
  · have hy := root_odd hn he' hd
    have h₀ := Nat.even_mul.mp (even_iff_two_dvd.mpr (dvd_trans he' he))
    have hz' : Odd z₀ := by
      simp only [Nat.even_iff,Nat.odd_iff] at h₀ hy ⊢
      omega
    obtain ⟨h,hy⟩ := hy
    obtain ⟨k,hz'⟩ := hz'
    let u := h+k+1
    let v := h-k
    have hu : y₀+z₀ = 2*u := by unfold u;omega
    have hv : y₀-z₀ = 2*v := by unfold v;omega
    have hw : u+v = y₀ := by omega
    have ht : 2 ∣ u*v := by
      rw [← even_iff_two_dvd,Nat.even_mul,Nat.even_iff,Nat.even_iff]
      omega
    have h₁ : n ∣ 4*(u*v) := by
      rw [hu,hv,show 2*u*(2*v)=4*(u*v) by ring] at he
      exact he
    refine ⟨1,u,v,by decide,by decide,Nat.coprime_one_left _,by omega,by omega,?_,by rw [hw,one_mul]⟩
    apply (hn.dvd_pow_iff_dvd (by decide : 3 ≠ 0)).mp
    apply dvd_trans h₁
    rw [pow_succ]
    exact mul_dvd_mul (show 4 ∣ (u*v)^2 from pow_dvd_pow_of_dvd ht 2) dvd_rfl
  · have ho := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp he')
    have h₁ : y₀+z₀+(y₀-z₀)=2*y₀ := by omega
    refine ⟨4,y₀+z₀,y₀-z₀,by decide,by decide,(Nat.coprime_two_left.mpr ho).pow_left 2,
      by omega,by omega,he,?_⟩
    rw [h₁];ring

theorem distribute (hu : 0 < u) (hv : 0 < v) (hd : n ∣ u*v) :
    ∃ a b r s : ℕ, n = a*b ∧ u = a*r ∧ v = b*s ∧ 0 < r ∧ 0 < s := by
  obtain ⟨a,b,⟨r,hr⟩,⟨s,hs⟩,hab⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  exact ⟨a,b,r,s,hab,hr,hs,Nat.pos_of_mul_pos_left (hr ▸ hu : 0 < a*r),
    Nat.pos_of_mul_pos_left (hs ▸ hv : 0 < b*s)⟩

#print axioms normalize_roots
end E307.PS.Gate

