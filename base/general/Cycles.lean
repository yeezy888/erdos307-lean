import LineBound

open Finset
namespace E307.Shift
variable {A B S T : Bag} {a b d p n m K J u c : ℕ} {w : ℕ → ℕ}
variable {z : ℤ} {X L H : ℕ}


theorem optimize (X : ℕ) (hj : 0 < J) :
    ∃ u : ℕ, 0 < u ∧ 2*J*(u+1) ≤ Nat.sqrt (2*J*X) + 4*J ∧
      X/u ≤ Nat.sqrt (2*J*X) := by
  let t := Nat.sqrt (2*J*X)
  let u := t/(2*J)+1
  have hh : 0 < 2*J := by omega
  have hp : 0 < u := Nat.succ_pos _
  refine ⟨u,hp,?_,?_⟩
  · have he := Nat.mul_div_le t (2*J)
    change 2*J*(t/(2*J)+1+1) ≤ t+4*J
    rw [Nat.mul_succ,Nat.mul_succ]
    omega
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    apply Nat.lt_of_mul_lt_mul_left (a := 2*J)
    have ht : 2*J*X < (t+1)*(t+1) := Nat.lt_succ_sqrt _
    have h₁ : t+1 ≤ 2*J*u := Nat.lt_mul_div_succ t hh
    refine lt_of_lt_of_le ht ?_
    rw [mul_left_comm (2*J)]
    exact Nat.mul_le_mul_left _ h₁

/-- Explicit square-root bound, valid on every closed interval [L,L+X]. -/
theorem sqrt_bound (hz : z ≠ 0)
    (hs : ∀ n ∈ S, L ≤ n ∧ n ≤ L+X ∧ Line z n) :
    let j := Nat.log 2 (L+X)+1
    let t := Nat.sqrt (2*j*X)
    S.card ≤ max (t+4*j) (2*z.natAbs) + t := by
  obtain ⟨u,hu,hu₁,hu₂⟩ := optimize X (Nat.succ_pos (Nat.log 2 (L+X)))
  exact le_trans (line_bound hz hu hs) (Nat.add_le_add (max_le_max hu₁ le_rfl) hu₂)

theorem d_fact (ha : Primes A) (hp : p ∈ A) : (D A).factorization p = 1 := by
  unfold D
  rw [Nat.factorization_prod_apply (fun r hr => (ha r hr).ne_zero),sum_eq_single_of_mem _ hp]
  · simp [(ha p hp).factorization]
  · intro r hr hne
    simp [(ha r hr).factorization,Ne.symm hne]

theorem arith_D (ha : Primes A) : arith (D A) = N A := by
  unfold arith N
  rw [show (D A).primeFactors = A from Nat.primeFactors_prod ha]
  refine sum_congr rfl fun p hp => ?_
  rw [d_fact ha hp,one_mul]
  apply Nat.eq_of_mul_eq_mul_right (ha p hp).pos
  rw [Nat.div_mul_cancel (dvdD hp),splitD hp]

theorem d_regular (ha : Primes A) : regular (D A) := by
  intro p hp
  rw [show (D A).primeFactors = A from Nat.primeFactors_prod ha] at hp
  rw [d_fact ha hp]
  exact (ha p hp).one_lt

theorem on_line (ha : Primes A) (hb : Primes B) (he : mass A * mass B = 1)
    (hd : (D B:ℤ) - D A = z) : Line z (D A) :=
  ⟨(posD ha).ne',d_regular ha,by rw [arith_D ha,←exchange ha hb he,hd]⟩

theorem gap_ne (ha : Primes A) (hb : Primes B) (he : mass A * mass B = 1) :
    (D B:ℤ) - D A ≠ 0 := by
  intro hh
  have h : D B = D A := by omega
  have h₁ : W (fun _ => 1) A = N A := by simp [W,N]
  have h₂ : Good (fun _ => 1) A := ⟨ha,fun p hp => ⟨Nat.one_pos,(ha p hp).one_lt⟩⟩
  exact h₂.neq (h₁.trans ((exchange ha hb he).symm.trans h))

def Sol (x : Bag × Bag) := Primes x.1 ∧ Primes x.2 ∧ mass x.1 * mass x.2 = 1

theorem sol_inj {x y : Bag × Bag} (hx : Sol x) (hy : Sol y)
    (h : D x.1 = D y.1) : x = y := by
  have he := recover_set hx.1 hy.1 h
  have he' : D x.2 = D y.2 := by
    rw [exchange hx.1 hx.2.1 hx.2.2, exchange hy.1 hy.2.1 hy.2.2,he]
  exact Prod.ext he (recover_set hx.2.1 hy.2.1 he')

/-- Number of ordered prime-set solutions with a prescribed signed gap
    between products. No restriction on either cardinality. -/
theorem fixed_gap {F : Finset (Bag × Bag)} (hs : ∀ x ∈ F, Sol x ∧
    L ≤ D x.1 ∧ D x.1 ≤ L+X ∧ (D x.2:ℤ) - D x.1 = z) :
    let j := Nat.log 2 (L+X)+1
    let t := Nat.sqrt (2*j*X)
    F.card ≤ max (t+4*j) (2*z.natAbs) + t := by
  rcases F.eq_empty_or_nonempty with h0 | ⟨x,hx⟩
  · simp [h0]
  obtain ⟨⟨ha,hb,h⟩,_,_,he⟩ := hs x hx
  have hz : z ≠ 0 := he ▸ gap_ne ha hb h
  have hi : Set.InjOn (fun y : Bag × Bag => D y.1) (↑F) :=
    fun u hu v hv huv => sol_inj (hs u hu).1 (hs v hv).1 huv
  rw [← card_image_of_injOn hi]
  refine sqrt_bound (L := L) (X := X) hz ?_
  intro n hn
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hn
  obtain ⟨⟨ha',hb',h'⟩,hl,hr,hd⟩ := hs y hy
  exact ⟨hl,hr,on_line ha' hb' h' hd⟩

#print axioms sqrt_bound
#print axioms fixed_gap
end E307.Shift

