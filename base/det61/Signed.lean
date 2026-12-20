import ModPair
open Finset
namespace E307.Det

set_option maxHeartbeats 2500000

theorem signed_ordered (certs : All) {P Q : Bag} {p q : ℕ} (hp : Primes P) (hq : Primes Q)
    (e : mass P*mass Q=1) (hc : (P ∪ Q).card=61)
    (h : p ∈ P) (h' : q ∈ Q) (hle : D (P.erase p) ≤ D (Q.erase q))
    (hit : Short (D (P.erase p)) (D (Q.erase q)) p q) : False := by
  have hd := separated hp hq e
  have hg := hp.sub (erase_subset p P)
  have hf := hq.sub (erase_subset q Q)
  obtain ⟨K,hK,_,hpK,hqK⟩ := pair_gap certs hp hq e hc h h'
  have hu := mass_bound hp hq e hc (erase_subset p P)
  have hv := mass_bound hq hp (by rw [mul_comm,e]) (by rw [union_comm,hc]) (erase_subset q Q)
  have hm := relation_high hit (hp p h)
  obtain ⟨h₁,h₂,h₃⟩ := skew (posD hg) (posD hf) hle (by omega) (by omega) hpK hqK hK hm
  have ht := single_height certs hp hq e hc
  have hr := mass_bound hp hq e hc (Subset.refl P)
  rw [← exchange hp hq e, ← splitD h, ← splitD h'] at hr
  rw [← splitD h] at ht
  have h₄ := (tail_side61 hp hq e hc h h₃).1
  have hx : p*N (P.erase p)+D (P.erase p)=D (Q.erase q)*q := by
    rw [← splitN hp h,splitD h',exchange hp hq e]
  have hb : (D (Q.erase q)).Coprime (D P) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro x hx
    apply Nat.coprime_prod_right_iff.mpr
    intro y hy
    exact (Nat.coprime_primes (hf x hx) (hp y hy)).mpr
      (by rintro rfl; exact disjoint_left.mp hd hy (mem_erase.mp hx).2)
  have ha : (D (P.erase p)).Coprime (D (Q.erase q)) :=
    hb.symm.of_dvd_left (dvd_of_sub (erase_subset p P))
  have ht' : (D (P.erase p)).Coprime K := by
    have hh := ha.pow_right 2
    have he := (Nat.coprime_add_mul_right_right _ _ (N (Q.erase q))).mpr hh
    rw [mul_comm (N _),← hpK] at he
    exact he.of_dvd_right (dvd_mul_right _ _)
  exact block_relation hit hx hqK h₄ (by omega) ht' (hb.of_dvd_right (dvdD h))
    (tiny (posD hg) hle (by omega) h₁ h₂ h₄ ht hr hm)

theorem no_short (certs : All) {P Q : Bag} {p q : ℕ} (hp : Primes P) (hq : Primes Q)
    (e : mass P*mass Q=1) (hc : (P ∪ Q).card=61)
    (h : p ∈ P) (h' : q ∈ Q) :
    ¬ Short (D (P.erase p)) (D (Q.erase q)) p q := by
  intro hit
  rcases le_total (D (P.erase p)) (D (Q.erase q)) with hl|hl
  · exact signed_ordered certs hp hq e hc h h' hl hit
  · exact signed_ordered certs hq hp (by rw [mul_comm,e]) (by rw [union_comm,hc]) h' h hl (swap hit)

end E307.Det
#print axioms E307.Det.no_short

