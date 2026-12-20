import FourShape

namespace E307
open Finset
set_option maxHeartbeats 1200000

theorem missing {A : Bag} (ha : Primes A) {f : ℕ} (hf : Nat.Prime f) (hd : f ∣ N A) :
    ¬ f ∣ D A := by
  intro hh
  have he : Nat.gcd (D A) (N A) = 1 := reduced ha
  have h := Nat.dvd_gcd hh hd
  rw [he] at h
  exact hf.ne_one (Nat.dvd_one.mp h)

theorem four_data {P Q : Bag} (hp : Primes P) (hq : Primes Q) (ht : P.card = 4)
    (e : mass P * mass Q = 1) (hc : (P ∪ Q).card ≤ 67) :
    Q.card ≤ 62 ∧ (∃ r f : ℕ, Primes (insert r (insert f Q)) ∧
      (∀ p ∈ insert r (insert f Q), 5 ≤ p) ∧
      118923/100000 ≤ mass (insert r (insert f Q))) ∧
    (∃ a d : ℕ, 0 < a ∧ a ≤ 600 ∧ 0 < d ∧ d ≤ 600 ∧
      ((d : ℚ) - (a : ℚ) * mass Q) * (D Q : ℚ) = (d : ℚ)^2) := by
  obtain ⟨g,hg,hbig,hm⟩ := max_four hp hq ht e hc
  let A := P.erase g
  have ha : Primes A := hp.sub (erase_subset g P)
  have h3 : A.card = 3 := by unfold A; rw [card_erase_of_mem hg, ht]
  have he : mass A + 1/(g : ℚ) = mass P := splitMass hg
  have ht' : 1/(g : ℚ) ≤ 1/100000 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hbig)
  obtain ⟨r,hr,hr',hA⟩ := triple_shape ha h3 (by linarith only [ht',he,hm])
  have hd : D A = 6*r := by
    rw [hA]
    simp [D, show 2 ≠ r by omega, show 3 ≠ r by omega]
    ring
  have hn : N A = 5*r + 6 := by
    rw [hA, triple_num (by decide : 2 < 3) (show 3 < r by omega)]
  have hD : D Q = g * N A + D A := by rw [exchange hp hq e, splitN hp hg]
  have hN : N Q = D A * g := by
    rw [← exchange hq hp (by rw [mul_comm, e])]
    exact (splitD hg).symm
  have hsub : A ⊆ P := erase_subset g P
  have h2 : 2 ∈ A := by rw [hA]; simp
  have h3' : 3 ∈ A := by rw [hA]; simp
  have hrm : r ∈ A := by rw [hA]; simp
  have hno : ∀ p ∈ A, p ∉ Q := fun p hh =>
    disjoint_left.mp (separated hp hq e) (hsub hh)
  have hodd : D Q % 2 = 1 := by
    have hh : ¬ 2 ∣ D Q := by
      rw [exchange hp hq e]
      intro hdv
      exact missing hp Nat.prime_two hdv (dvdD (hsub h2))
    omega
  have heven := parity hodd
  have htw : 2 ∣ N Q := by rw [hN]; exact dvd_mul_of_dvd_left (dvdD h2) g
  have hev := Nat.mod_eq_zero_of_dvd htw
  rw [card_union_of_disjoint (separated hp hq e)] at hc
  have hqc : Q.card ≤ 62 := by omega
  refine ⟨hqc, ?_, ?_⟩
  · obtain ⟨f,hf,hf'⟩ := Nat.exists_prime_and_dvd (show N A ≠ 1 by omega)
    have hna := missing ha hf hf'
    have hnf : f ∉ Q := by
      intro h
      have hh := dvdD h
      rw [hD] at hh
      exact hna ((Nat.dvd_add_right (dvd_mul_of_dvd_right hf' g)).mp hh)
    have hnA : f ∉ A := fun h => hna (dvdD h)
    have hfr : r ≠ f := fun h => hnA (h ▸ hrm)
    have h5 : ∀ p : ℕ, Nat.Prime p → p ≠ 2 → p ≠ 3 → 5 ≤ p := by
      intro p pp h2' h3''
      have hu := pp.two_le
      have ho := pp.eq_two_or_odd
      omega
    have hf5 : 5 ≤ f := h5 f hf (fun h => hnA (h.symm ▸ h2)) (fun h => hnA (h.symm ▸ h3'))
    have hq5 : ∀ p ∈ Q, 5 ≤ p := by
      intro p h
      exact h5 p (hq p h) (fun he' => hno 2 h2 (he' ▸ h)) (fun he' => hno 3 h3' (he' ▸ h))
    refine ⟨r, f, ?_, ?_, ?_⟩
    · intro p h
      simp only [mem_insert] at h
      rcases h with rfl | rfl | h
      · exact ha _ hrm
      · exact hf
      · exact hq p h
    · intro p h
      simp only [mem_insert] at h
      rcases h with rfl | rfl | h
      · exact hr
      · exact hf5
      · exact hq5 p h
    · have hfmax : f ≤ 5*r+6 := by
        rw [← hn]
        exact Nat.le_of_dvd (by omega) hf'
      have hh : (5/6 + 1/(r : ℚ) + 1/(g : ℚ)) * mass Q = 1 := by
        rw [hA, triple_mass (by decide : 2 < 3) (show 3 < r by omega)] at he
        norm_num at he
        rw [← he] at e
        convert e using 1
        ring
      have hgoal := auxiliary_mass hr hf.pos hfmax (by positivity) ht' (mass_nonneg Q) hh
      have hnr : r ∉ insert f Q := by simp [hfr,hno r hrm]
      unfold mass
      rw [sum_insert hnr, sum_insert hnf, ← add_assoc]
      exact hgoal
  · refine ⟨N A, D A, by omega, by omega, by omega, by omega, ?_⟩
    have h1 := ratio hq
    rw [hN, Nat.cast_mul] at h1
    have h2' : (D Q : ℚ) = (g : ℚ) * N A + D A := by exact_mod_cast hD
    have h3'' := congrArg (fun x : ℚ => (D A : ℚ)*x) h2'
    have h4 := congrArg (fun x : ℚ => (N A : ℚ)*x) h1
    linarith only [h3'',h4]

end E307
