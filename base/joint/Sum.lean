import Jump

/-! The determinant after a sum-divisible deletion. -/
namespace E307.SumCase
open Finset
set_option maxHeartbeats 2200000

variable {a b u v p q K t : ℕ}

theorem positive_gap (_ha : 0 < a) (hb : 0 < b) (hp : 0 < p)
    (h : p*u+a=b*q) (h' : q*v+b=a*p) :
    ∃ K, 0<K ∧ K+u*v=a*b ∧ K*p=b^2+a*v ∧ K*q=a^2+b*u := by
  have h1 : u*v*p + (b^2+a*v) = a*b*p := by
    calc
      _ = (p*u+a)*v + b^2 := by ring
      _ = b * (q*v+b) := by rw [h]; ring
      _ = _ := by rw [h']; ring
  have h2 : u*v*q + (a^2+b*u) = a*b*q := by
    calc
      _ = (q*v+b)*u + a^2 := by ring
      _ = a * (p*u+a) := by rw [h']; ring
      _ = _ := by rw [h]; ring
  have hu : u*v < a*b := by
    apply lt_of_mul_lt_mul_right _ hp.le
    have hb2 : 0 < b^2 := by positivity
    omega
  let K := a*b-u*v
  have he : K+u*v=a*b := by unfold K; omega
  refine ⟨K,by omega,he,?_,?_⟩
  · rw [←he,add_mul] at h1
    omega
  · rw [←he,add_mul] at h2
    omega

theorem offsets (ha : 0 < a) (hb : 0 < b) (hpa : Nat.Coprime a p)
    (h : p*u+a=b*q) (hs : p+q=a*b*t) :
    ∃ i, 0<i ∧ i*a=u+b ∧ i*p+1=t*b^2 ∧ (i ∣ b → i=1) := by
  have he : (u+b)*p+a = a*(t*b^2) := by
    calc
      _ = (p*u+a)+p*b := by ring
      _ = b*(p+q) := by rw [h]; ring
      _ = _ := by rw [hs]; ring
  have hd : a ∣ (u+b)*p := by
    apply (Nat.dvd_add_left (dvd_refl _)).mp
    rw [he]
    exact dvd_mul_right _ _
  obtain ⟨i,hi⟩ := hpa.dvd_of_dvd_mul_right hd
  have hi' : i*a = u+b := (mul_comm i a).trans hi.symm
  have hi0 : 0<i := by
    by_contra! h0
    rw [show i = 0 by omega,zero_mul] at hi'
    omega
  have he' : i*p+1=t*b^2 := by
    apply Nat.eq_of_mul_eq_mul_left ha
    rw [hi] at he
    exact (show a*(i*p+1) = a*i*p+a by ring).trans he
  refine ⟨i,hi0,hi',he',?_⟩
  intro h0
  apply Nat.eq_one_of_dvd_one
  apply (Nat.dvd_add_right (dvd_mul_right i p)).mp
  rw [he',pow_two]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h0 _) _

theorem algebra (ha : 0 < a) (hb : 0 < b) (hp : 0 < p)
    (hab : Nat.Coprime a b) (hpa : Nat.Coprime a p) (hqb : Nat.Coprime b q)
    (h : p*u+a=b*q) (h' : q*v+b=a*p) (hs : a*b ∣ p+q) :
    1+u*v=a*b ∧ p=b^2+a*v ∧ q=a^2+b*u ∧ (a=u+b ∨ b=v+a) := by
  obtain ⟨t,ht⟩ := hs
  have ht0 : 0 < t := by
    by_contra! h0
    rw [show t=0 by omega,mul_zero] at ht
    omega
  obtain ⟨i,hi,ei,_,di⟩ := offsets ha hb hpa h ht
  obtain ⟨j,hj,ej,_,dj⟩ := offsets hb ha hqb h' (t:=t) (by rw [add_comm,ht,mul_comm b a])
  obtain ⟨K,hK,he,ep,eq⟩ := positive_gap ha hb hp h h'
  have ek : K*t=i+j := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha hb)
    calc
      _ = K*(p+q) := by rw [ht]; ring
      _ = b^2+a*v+(a^2+b*u) := by rw [mul_add,ep,eq]
      _ = b*(u+b)+a*(v+a) := by ring
      _ = _ := by rw [← ei,← ej]; ring
  have ub : K ≤ i+j := by
    rw [← ek]
    simpa using Nat.mul_le_mul_left K (show 1 ≤ t from ht0)
  have key : K+i*j*a*b=i*a^2+j*b^2 := by
    calc
      _ = K+(i*a)*(j*b) := by ring
      _ = (K+u*v)+(u*a+b*v+a*b) := by rw [ei,ej]; ring
      _ = (u+b)*a+(v+a)*b := by rw [he]; ring
      _ = _ := by rw [← ei,← ej]; ring
  have rel : ∀ z : ℕ, z ∣ a → z ∣ b → z=1 :=
    fun _ x y => (hab.coprime_dvd_left x).eq_one_of_dvd y
  obtain ⟨e,hone⟩ := descent (show Form i j a b K from
    ⟨hi,hj,ha,hb,hK,ub,key,rel,dj,di⟩)
  rw [e,one_mul] at ep eq
  rw [e] at he
  refine ⟨he,ep,eq,?_⟩
  rcases hone with hi|hj
  · left; simpa only [hi,one_mul] using ei
  · right; simpa only [hj,one_mul] using ej

#print axioms algebra

end E307.SumCase

