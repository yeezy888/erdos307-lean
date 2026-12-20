import DiffX

/-! A restriction on the offset and its consequences for actual solutions. -/
namespace E307.Diff
open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {x y a b u v p q K t : ℕ}

open E307.Joint
variable {S T P Q : Bag} {j : ℕ}

theorem boundX (h : Branch x j S T) (hg : 1+N S*N T=D S*D T) (hx : 0<x) :
    (x=5 ∨ 11≤x) ∧ (∀ s, Odd s → x ≠ s^2) ∧
    x % 2525 ≠ 3 ∧ x % 6975 ≠ 4 ∧ x % 28 ≠ 8 := by
  have hn : ∀ s, Odd s → x ≠ s^2 := fun _ hs he => no_odd_square h hg hs he
  have hr : x+2 ∣ D S := by rw [h.da]; exact rank_two _ _
  have h4 : ¬4 ∣ x+2 := fun h' => squarefree h.hs Nat.prime_two (h'.trans hr)
  have h9 : ¬9 ∣ x+2 := fun h' => squarefree h.hs (by decide : Nat.Prime 3) (h'.trans hr)
  refine ⟨?_,hn,restrictions h⟩
  have h1 : x ≠ 1 := hn 1 (by exact Nat.odd_iff.mpr rfl)
  have h2 : x ≠ 9 := hn 3 (by exact Nat.odd_iff.mpr rfl)
  obtain ⟨h3,h4',h8⟩ := restrictions h
  omega

theorem classify (h : Realized S T p q) :
    ∃ x : ℕ, (x=5 ∨ 11≤x) ∧ N S=x*D S+D T ∧ N T+D T=D S ∧
      (D T)^2=1+x*D S*N T ∧ D T%2=1 ∧
      (∀ s, Odd s → x ≠ s^2) ∧ x % 2525 ≠ 3 ∧ x % 6975 ≠ 4 ∧ x % 28 ≠ 8 := by
  obtain ⟨x,j,hx,hj⟩ := h.path
  obtain ⟨hu,hr⟩ := boundX hj h.gap hx
  exact ⟨x,hu,by rw [hj.na,hj.da,hj.db],by rw [hj.da,hj.db,hj.nb],
    detB hj h.gap,odd_tail hj h.gap (by omega),hr⟩

theorem union_num (hs : Primes S) (ht : Primes T) (hd : Disjoint S T) :
    N (S ∪ T) = N S*D T+D S*N T := by
  have hu : Primes (S ∪ T) := by
    intro p hp
    exact (mem_union.mp hp).elim (hs p) (ht p)
  have he : (N (S ∪ T):ℚ) = (N S:ℚ)*D T+(D S:ℚ)*N T := by
    rw [←ratio hu, ←ratio hs,←ratio ht,show D (S ∪ T) = D S*D T from prod_union hd,
      show mass (S ∪ T) = mass S+mass T from sum_union hd]
    push_cast
    ring
  exact_mod_cast he

def C (P Q : Bag) (p q : ℕ) := D (P.erase p) * D (Q.erase q)
def Der (P Q : Bag) (p q : ℕ) := N (P.erase p ∪ Q.erase q)
def Squares (P Q : Bag) (p q : ℕ) := D (P.erase p)^2+D (Q.erase q)^2

theorem excess (hp : Primes P) (hq : Primes Q) (e : mass P*mass Q=1) (hit : Hit P Q p q) :
    ∃ k, (k=4 ∨ 10≤k) ∧ Der P Q p q = Squares P Q p q+k*C P Q p q := by
  obtain ⟨x,hx,h₁,h₂,_⟩ := classify (realize hp hq e hit)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show x≠0 by omega)
  have hd := (separated hp hq e).mono (erase_subset p P) (erase_subset q Q)
  refine ⟨k,by omega,?_⟩
  rw [Der,union_num (hp.sub (erase_subset _ _)) (hq.sub (erase_subset _ _)) hd,
    Squares,C,h₁,hk]
  nlinarith only [congrArg (fun y => D (P.erase p)*y) h₂]

theorem more_six (hp : Primes P) (hq : Primes Q) (e : mass P*mass Q=1)
    (hit : Hit P Q p q) : 6 < mass (P.erase p ∪ Q.erase q) := by
  obtain ⟨k,hk,he⟩ := excess hp hq e hit
  have hs := hp.sub (erase_subset p P)
  have ht := hq.sub (erase_subset q Q)
  have hd := (separated hp hq e).mono (erase_subset p P) (erase_subset q Q)
  have hu : Primes (P.erase p ∪ Q.erase q) := by
    intro r hr
    exact (mem_union.mp hr).elim (hs r) (ht r)
  have hx : D (P.erase p) ≠ D (Q.erase q) := by
    obtain ⟨_,_,_,h₂,_⟩ := classify (realize hp hq e hit)
    have h3 := SumCase.nontrivial hq hp ((mul_comm _ _).trans e) hit.2.1 hit.1
    omega
  have hj : 2*C P Q p q < Squares P Q p q := by
    unfold C Squares
    have ht' : 0 < ((D (P.erase p):ℤ) - D (Q.erase q))^2 := by
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hx))
    zify
    nlinarith only [ht']
  have hg : 6 * D (P.erase p ∪ Q.erase q) < N (P.erase p ∪ Q.erase q) := by
    rw [show D (P.erase p ∪ Q.erase q)=C P Q p q from prod_union hd]
    change _ < Der P Q p q
    rw [he]
    nlinarith only [hj,Nat.mul_le_mul_right (C P Q p q) (show 4≤k by omega)]
  apply lt_of_mul_lt_mul_left _ (posD' hu).le
  rw [ratio hu,mul_comm]
  exact_mod_cast hg

#print axioms classify
#print axioms excess
#print axioms more_six
end E307.Diff
