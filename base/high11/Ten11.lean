import Split11

/-! Upper bound on the denominator of the ten-element block. -/
namespace E307.Level11
open Finset
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

theorem dropOne {S : Bag} {k : ℕ} (_hp : Primes S) (hc : S.card = k+1) :
    ∃ x ∈ S, (S.erase x).card = k ∧ (∀ y ∈ S, x ≤ y) := by
  have hn : S.Nonempty := card_pos.mp (by omega)
  exact ⟨S.min' hn,min'_mem _ _, by rw [card_erase_of_mem (min'_mem S hn),hc]; omega,
    fun _ hy => min'_le _ _ hy⟩

theorem maxDen {S : Bag} {k : ℕ}
    (hc : S.card = k) (hl : ∀ p ∈ S, p < 797) : D S ≤ 796^k := by
  subst k
  apply prod_le_pow_card
  exact fun p hp => Nat.le_of_lt_succ (hl p hp)

theorem prod10 {G : Bag} (hg : Primes G) (hc : G.card = 10)
    (h2 : 2 ∈ G) (hu : ∀ p ∈ G, p < 797) (hl : 92/100 < mass G) :
    D G < 2^75 := by
  let F := G.erase 2
  have hf : Primes F := hg.sub (erase_subset _ _)
  have cf : F.card = 9 := by unfold F; rw [card_erase_of_mem h2,hc]
  obtain ⟨x,hx,cx,mx⟩ := dropOne hf cf
  let R := F.erase x
  have hr : Primes R := hf.sub (erase_subset _ _)
  obtain ⟨y,hy,cy,my⟩ := dropOne hr cx
  let S := R.erase y
  have hs : Primes S := hr.sub (erase_subset _ _)
  obtain ⟨w,hw,cw,mw⟩ := dropOne hs cy
  have hx3 : 3 ≤ x := by
    have h0 := (hf x hx).two_le
    have h1 := (mem_erase.mp hx).1
    omega
  have hxy : x < y :=
    lt_of_le_of_ne (mx y (mem_erase.mp hy).2) (mem_erase.mp hy).1.symm
  have hx21 : x ≤ 21 := by
    by_contra! he
    have h := tail (A := F) (b := 22) (by decide) (fun u hm => le_trans he (mx u hm))
    rw [cf] at h
    have eq : mass F + 1/(2:ℚ) = mass G := by simpa [F] using splitMass h2
    norm_num at h
    linarith
  have eq2 : mass F + 1/(2:ℚ) = mass G := by simpa [F] using splitMass h2
  have eqx : mass R + 1/(x:ℚ) = mass F := splitMass hx
  have eqy : mass S + 1/(y:ℚ) = mass R := splitMass hy
  have hden : D G = D S * y * x * 2 := by
    rw [← splitD h2, ← splitD hx, ← splitD hy]
  have hdu : ∀ t ∈ S, t < 797 := by
    exact fun _ ht => hu _ (mem_erase.mp (mem_erase.mp (mem_erase.mp ht).2).2).2
  have htail : D S ≤ 796^7 := maxDen cy hdu
  have htail' : D S ≤ 796^6 * w := by
    rw [← splitD hw]
    exact Nat.mul_le_mul_right w (maxDen cw fun t ht => hdu t (mem_erase.mp ht).2)
  have aux (r t : ℕ) (hu' : x ≤ r) (hv : y ≤ t) :
      D G ≤ D S * t * r * 2 := by
    rw [hden]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hv) hu')
  by_cases h3 : x = 3
  · have ix : 1/(x:ℚ) = 1/3 := by rw [h3]; norm_num
    have hy92 : y ≤ 92 := by
      by_contra! he
      have h := tail (A := R) (b := 93) (by decide) (fun u hm => le_trans he (my u hm))
      rw [show R.card = 8 from cx] at h
      norm_num at h
      linarith
    by_cases h29 : y ≤ 29
    · have h := aux 3 29 h3.le h29
      omega
    · have h31 : 31 ≤ y := by
        have hn : y ≠ 30 := by
          intro e
          have he := hr y hy
          rw [e] at he
          exact (by decide : ¬Nat.Prime 30) he
        omega
      have iy : 1/(y:ℚ) ≤ 1/31 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h31)
      have hw128 : w ≤ 128 := by
        by_contra! he
        have h := tail (A := S) (b := 129) (by decide) (fun u hm => le_trans he (mw u hm))
        rw [show S.card = 7 from cy] at h
        norm_num at h
        linarith
      have h := aux 3 92 h3.le hy92
      omega
  · have h5 : 5 ≤ x := by
      have hn : x ≠ 4 := by
        intro e
        have he := hf x hx
        rw [e] at he
        exact (by decide : ¬Nat.Prime 4) he
      omega
    have h7 : 7 ≤ y := by
      have hn : y ≠ 6 := by
        intro e
        have he := hr y hy
        rw [e] at he
        exact (by decide : ¬Nat.Prime 6) he
      omega
    have ix : 1/(x:ℚ) ≤ 1/5 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h5)
    have iy : 1/(y:ℚ) ≤ 1/7 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h7)
    have hy36 : y ≤ 36 := by
      by_contra! he
      have h := tail (A := R) (b := 37) (by decide) (fun u hm => le_trans he (my u hm))
      rw [show R.card = 8 from cx] at h
      norm_num at h
      linarith
    have hw90 : w ≤ 90 := by
      by_contra! he
      have h := tail (A := S) (b := 91) (by decide) (fun u hm => le_trans he (mw u hm))
      rw [show S.card = 7 from cy] at h
      norm_num at h
      linarith
    have h := aux 21 36 hx21 hy36
    omega

end E307.Level11

