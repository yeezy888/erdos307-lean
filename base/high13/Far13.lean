import Gap13

/-! An integer forced by the two exchange equalities when the opposite prime is unbounded. -/
namespace E307.Level13
open Finset
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

def FarWitness (G R : Bag) : Prop :=
  Primes G ∧ Primes R ∧ Disjoint G R ∧ G.card = 12 ∧ R.card = 47 ∧ 2 ∈ G ∧
  ∃ t : ℕ, 1000000 < t ∧ ∃ δ : ℚ, 0 < δ ∧ δ < 1/2^217 ∧
    mass G + 1/mass G = mass (G ∪ R) + 1/(t:ℚ) + δ ∧
    D G ^ 4 + D G * N G * D (G ∪ R) +
        t * D G * N G * N (G ∪ R) =
      t * (D G ^ 2 + N G ^ 2) * D (G ∪ R)

theorem unionN {G R : Bag} (hg : Primes G) (hr : Primes R) (hd : Disjoint G R) :
    N (G ∪ R) = N G * D R + D G * N R := by
  have h : (N (G ∪ R):ℚ) = N G * (D R:ℚ) + D G * (N R:ℚ) := by
    rw [← ratio (primeUnion hg hr),← ratio hg,← ratio hr,
        show mass (G ∪ R) = mass G + mass R from sum_union hd,
        show D (G ∪ R) = D G * D R from prod_union hd]
    push_cast
    ring
  exact_mod_cast h

theorem terminal {d a c b t z : ℕ} (h1 : c*t = a*z + d) (h2 : d*z = b*t + c) :
    d^4 + d*a*(d*c) + t*d*a*(a*c+d*b) = t*(d^2+a^2)*(d*c) := by
  have hh : d^2 + a*c + t*a*b = t*d*c := by
    calc
      _ = a*(b*t+c) + d*d := by ring
      _ = a*(d*z) + d*d := by rw [h2]
      _ = d*(a*z+d) := by ring
      _ = _ := by rw [← h1]; ring
  calc
    _ = d^2*(d^2 + a*c + t*a*b) + t*d*a^2*c := by ring
    _ = _ := by rw [hh]; ring

theorem Low.far {P Q : Bag} {z t : ℕ} (h : Low P Q z)
    (ht : t ∈ Q) (ht' : 1000000 < t) : FarWitness (P.erase z) (Q.erase t) := by
  let G := P.erase z
  let R := Q.erase t
  have hg : Primes G := h.hp.sub (erase_subset _ _)
  have hr : Primes R := h.hq.sub (erase_subset _ _)
  have hd : Disjoint G R := h.toStart.disj.mono (erase_subset _ _) (erase_subset _ _)
  have hc : R.card = 47 := by unfold R; rw [card_erase_of_mem ht,h.cq]
  obtain ⟨_,he,he',hf⟩ := h.gap
  refine ⟨hg,hr,hd,h.toWithMax.dozen,hc,h.toWithMax.left,t,ht',_,he,he',?_,?_⟩
  · rw [show mass (G ∪ R) = mass G + mass R from sum_union hd,← hf]
    have h0 : mass R + 1/(t:ℚ) = mass Q := splitMass ht
    change mass G + (mass Q + err G Q) = mass G + mass R + 1/(t:ℚ) + err G Q
    rw [add_assoc (mass G) (mass R),h0,add_assoc]
  · have h1 : D R*t = N G*z + D G :=
      (splitD ht).trans ((exchange h.hp h.hq h.eq).trans (addN h.hp h.hz))
    have h2 : D G*z = N R*t + D R :=
      (splitD h.hz).trans ((exchange h.hq h.hp ((mul_comm _ _).trans h.eq)).trans (addN h.hq ht))
    rw [unionN hg hr hd, show D (G ∪ R) = D G * D R from prod_union hd]
    exact terminal h1 h2

end E307.Level13

