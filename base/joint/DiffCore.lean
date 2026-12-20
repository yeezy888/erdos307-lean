import DiffJump
import SumDelete

/-! Branch equations and a short exclusion of the second endpoint. -/
namespace E307.Diff
open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
variable {x y a b u v p q K t : ℕ}


theorem left_offset (ha : 0<a) (hb : 1<b) (hp : 0<p)
    (ht : 0<t) (hpa : Nat.Coprime a p)
    (h : p*u+a=b*q) (hs : q=p+a*b*t) :
    ∃ x, 0<x ∧ u=x*a+b ∧ x*p+1=t*b^2 := by
  have hm : 1<t*b^2 := by
    have h1 := Nat.mul_le_mul_right (b^2) (show 1 ≤ t from ht)
    nlinarith only [h1,hb]
  have he : u*p+a = b*p+a*(t*b^2) := by
    rw [mul_comm u,h,hs]; ring
  have hu : b<u := by
    apply lt_of_mul_lt_mul_right _ hp.le
    have h1 := Nat.mul_lt_mul_of_pos_left hm ha
    nlinarith only [he,h1]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hu.le
  have h1 : k*p+a=a*(t*b^2) := by rw [hk,add_mul] at he; omega
  have hd : a ∣ k*p := (Nat.dvd_add_left (dvd_refl _)).mp ⟨t*b^2,h1⟩
  obtain ⟨x,hx⟩ := hpa.dvd_of_dvd_mul_right hd
  have ex : x*p+1=t*b^2 := by
    apply Nat.eq_of_mul_eq_mul_left ha
    rw [hx] at h1
    exact (show a*(x*p+1)=a*x*p+a by ring).trans h1
  exact ⟨x,by by_contra! hl; rw [show x=0 by omega,zero_mul] at ex; omega,
    by rw [hk,hx];ring,ex⟩

theorem right_offset (hb : 0<b) (hq : 0<q) (hqb : Nat.Coprime b q)
    (h : q*v+b=a*p) (hs : q=p+a*b*t) :
    ∃ y, 0<y ∧ a=y*b+v ∧ y*q=t*a^2+1 ∧ (y ∣ a → y=1) := by
  have he : v*q+b*(t*a^2+1)=a*q := by
    calc
      _ = q*v+b+a*(a*b*t) := by ring
      _ = _ := by rw [h,hs];ring
  have hv : v<a := by
    apply lt_of_mul_lt_mul_right _ hq.le
    have h1 := Nat.mul_pos hb (show 0 < t*a^2+1 by omega)
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hv.le
  have h1 : k*q=b*(t*a^2+1) := by
    rw [show a*q=v*q+k*q from by rw [hk,add_mul]] at he
    omega
  obtain ⟨y,hy⟩ := hqb.dvd_of_dvd_mul_right (show b ∣ k*q from ⟨_,h1⟩)
  have ey : y*q=t*a^2+1 := by
    apply Nat.eq_of_mul_eq_mul_left hb
    rw [hy,mul_assoc] at h1
    exact h1
  refine ⟨y,by by_contra! hl; rw [show y=0 by omega,zero_mul] at ey; omega,
    by rw [hk,hy]; ring,ey,?_⟩
  intro h0
  have hd : y ∣ t*a^2 := by rw [pow_two]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h0 _) _
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hd).mp (by rw [← ey]; exact dvd_mul_right _ _))

theorem two_endpoint (hb : 1<b) (hv : 0<v) (pp : Nat.Prime p)
    (ha : a=2*b+v) (hx : x*p+1=b^2) (hp : 2*p=1+a*v) :
    b+1=p ∧ v=1 ∧ x+1=b := by
  have hl : b+1 ≤ p := by
    have hm := Nat.mul_le_mul_left a (show 1 ≤ v from hv)
    nlinarith only [ha,hm,hp,hv]
  have hd : p ∣ (b-1)*(b+1) := by
    refine ⟨x,?_⟩
    have hh : b-1+1=b := Nat.sub_add_cancel hb.le
    nlinarith only [hh,hx,congrArg (fun t => t*b) hh]
  have hp' : b+1=p := by
    rcases pp.dvd_mul.mp hd with h|h
    · have hm := Nat.le_of_dvd (show 0<b-1 by omega) h
      omega
    · have hm := Nat.le_of_dvd (show 0<b+1 by omega) h
      omega
  have hv' : v=1 := by
    have hm := Nat.mul_le_mul_left a (show 1 ≤ v from hv)
    nlinarith only [hm,ha,hp,hp',hv]
  refine ⟨hp',hv',?_⟩
  apply Nat.eq_of_mul_eq_mul_right pp.pos
  rw [←hp'] at hx ⊢
  nlinarith only [hx]

theorem unit_num {T : Bag} (hs : Primes T) (he : N T=1) : Nat.Prime (D T) := by
  have h1 : T.card ≤ 1 := by
    have h : (∑ _p ∈ T, (1:ℕ)) ≤ N T := by
      exact sum_le_sum fun _ _ => posD (hs.sub (erase_subset _ _))
    simpa [he] using h
  have h0 : T.card ≠ 0 := by
    intro hx
    rw [card_eq_zero.mp hx] at he
    simp [N] at he
  obtain ⟨r,hr⟩ := card_eq_one.mp (show T.card=1 by omega)
  subst T
  simpa [D] using hs r (mem_singleton_self _)

theorem adjacent (hb : Nat.Prime b) (pp : Nat.Prime p) (he : b+1=p) : b=2 := by
  rcases hb.eq_two_or_odd with h|hr
  · exact h
  · have hd : 2 ∣ p := by omega
    have hp := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp hd
    have h0 := hb.two_le
    omega

#print axioms two_endpoint
end E307.Diff
