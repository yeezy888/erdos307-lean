import HeightCore
open Finset
namespace E307.Det

set_option maxHeartbeats 2000000

theorem pair_gap (certs : All) {P Q : Bag} {p q : ℕ} (hp : Primes P) (hq : Primes Q)
    (e : mass P*mass Q=1) (hc : (P ∪ Q).card=61)
    (h : p ∈ P) (h' : q ∈ Q) :
    let a := D (P.erase p)
    let b := D (Q.erase q)
    let u := N (P.erase p)
    let v := N (Q.erase q)
    ∃ K, 10^41 < K ∧ K+u*v=a*b ∧ K*p=b^2+a*v ∧ K*q=a^2+b*u := by
  have hd := separated hp hq e
  have hd' := hd.mono (erase_subset p P) (erase_subset q Q)
  have hcg : (P.erase p ∪ Q.erase q).card = 59 := by
    rw [card_union_of_disjoint hd',card_erase_of_mem h,card_erase_of_mem h']
    rw [card_union_of_disjoint hd] at hc
    have h1 := card_pos.mpr (show P.Nonempty from ⟨p,h⟩)
    have h2 := card_pos.mpr (show Q.Nonempty from ⟨q,h'⟩)
    omega
  have hg := hp.sub (erase_subset p P)
  have hf := hq.sub (erase_subset q Q)
  have hx : p*N (P.erase p)+D (P.erase p)=D (Q.erase q)*q := by
    rw [← splitN hp h,splitD h',exchange hp hq e]
  have hy : q*N (Q.erase q)+D (Q.erase q)=D (P.erase p)*p := by
    rw [← splitN hq h',splitD h,exchange hq hp (by rw [mul_comm,e])]
  obtain ⟨K,hK,h₁,h₂,h₃⟩ := positive_gap (posD hg) (posD hf) (hp p h).pos hx hy
  have hm := gap59_of_all certs hg hf hd' hcg (by omega)
  exact ⟨K,by omega,h₁,h₂,h₃⟩

theorem single_height (certs : All) {P Q : Bag} (hp : Primes P) (hq : Primes Q)
    (e : mass P * mass Q = 1) (hc : (P ∪ Q).card = 61) : D P ≤ 2*10^150 := by
  have hh := height_of_all certs hp hq e hc
  rw [show D (P ∪ Q)=D P*D Q from prod_union (separated hp hq e)] at hh
  have h := mass_bound hq hp (by rw [mul_comm,e]) (by rw [union_comm,hc]) (Subset.refl Q)
  rw [← exchange hq hp (by rw [mul_comm,e])] at h
  apply root_mono
  have h₁ : 5*(D P*D P) ≤ 6*(D P*D Q) := by
    nlinarith only [Nat.mul_le_mul_left (D P) h]
  omega

end E307.Det

