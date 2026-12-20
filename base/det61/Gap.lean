import Collect
open Finset
namespace E307.Det

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 4096

lemma discriminant {a b c d K : ℕ} (h : K+c*d = a*b) :
    err (c*b) (a*d)*err (c*b) (a*d)+4*(a*b)*(a*b) = (c*b+a*d)*(c*b+a*d)+4*(a*b)*K := by
  let t := err (c*b) (a*d)
  have eq : t*t+4*(a*b)*(c*d) = (c*b+a*d)*(c*b+a*d) := by
    have hx : t+a*d=c*b ∨ t+c*b=a*d := by unfold t err; omega
    rcases hx with h | h
    · rw [show 4*(a*b)*(c*d) = 4*(c*b)*(a*d) by ring,← h]; ring
    · rw [show 4*(a*b)*(c*d) = 4*(c*b)*(a*d) by ring,← h]; ring
  change t*t+_ = _
  nlinarith only [eq,congrArg (fun x => 4*(a*b)*x) h]

theorem split_packet {a b c d K e : ℕ}
    (hp : packet (a*b) (c*b+a*d) e = true)
    (ha : 0 < a) (hK : K+c*d = a*b) :
    a*b ≤ 10^114 ∧ limit < K ∧ lengthBound (a*b) < a*K := by
  let t := err (c*b) (a*d)
  have ht := discriminant hK
  apply no_small_factor hp ht ha (dvd_mul_right a b) (y := c)
  change a*(c*b+a*d+t)=2*(a*b)*c ∨ a*(c*b+a*d)=2*(a*b)*c+a*t
  have hx : t+a*d=c*b ∨ t+c*b=a*d := by unfold t err; omega
  rcases hx with h | h
  · left; nlinarith only [congrArg (fun x => a*x) h]
  · right; nlinarith only [congrArg (fun x => a*x) h]

theorem split_M {G H : Bag} (hg : Primes G) (hh : Primes H) (hd : Disjoint G H) :
    Primes (G ∪ H) ∧ D (G ∪ H) = D G*D H ∧ N (G ∪ H) = N G*D H+D G*N H := by
  have hw : Primes (G ∪ H) := fun p hp => (mem_union.mp hp).elim (hg p) (hh p)
  have hc : D (G ∪ H) = D G * D H := prod_union hd
  have he : (N (G ∪ H) : ℚ) = (N G : ℚ)*D H+(D G : ℚ)*N H := by
    rw [← ratio hw, ← ratio hg, ← ratio hh, hc, show mass (G ∪ H)=mass G+mass H from sum_union hd]
    push_cast
    ring
  exact ⟨hw,hc,by exact_mod_cast he⟩

theorem factor_bound (certs : All) {G H : Bag} (hg : Primes G) (hh : Primes H)
    (hd : Disjoint G H) (hc : (G ∪ H).card = 59)
    (hs : 2-2/(B0 : ℚ) ≤ mass (G ∪ H))
    {K : ℕ} (hK : K+N G*N H = D G*D H) :
    D G*D H ≤ 10^114 ∧ limit < K ∧ lengthBound (D G*D H) < D G*K := by
  obtain ⟨hw,hC,hU⟩ := split_M hg hh hd
  obtain ⟨e,hp⟩ := certificates certs hw hc hs
  rw [hC,hU] at hp
  exact split_packet hp (posD hg) hK

theorem gap59_of_all (certs : All) {G H : Bag} (hg : Primes G) (hh : Primes H)
    (hd : Disjoint G H) (hc : (G ∪ H).card = 59)
    (h : N G*N H ≤ D G*D H) :
    10^41 + N G*N H < D G*D H := by
  let K := D G*D H - N G*N H
  have hK : K+N G*N H = D G*D H := Nat.sub_add_cancel h
  by_contra! hf
  have hk : K ≤ limit := by unfold limit; omega
  obtain ⟨hw,hC,hU⟩ := split_M hg hh hd
  have hs := gap_mass hw hc hk (t := err (N G*D H) (D G*N H))
    (by rw [hC,hU]; exact discriminant hK)
  exact (not_lt.mpr hk) (factor_bound certs hg hh hd hc hs hK).2.1

end E307.Det

