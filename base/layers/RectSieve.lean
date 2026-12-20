import LayerSymbols

open Finset
namespace E307.PS

variable {A B S : Bag} {s t : Finset Bag} {c : ℤ}
  {p q : Aux} {U V T J R K z : ℕ} {P : Finset Aux}

variable {F : Finset (Bag × Bag)}

set_option maxHeartbeats 800000

def Fits (c : ℤ) (J : ℕ) (x : Bag × Bag) :=
  ∃ z : ℕ, 0 < z ∧ z ≤ 2^(3*J) ∧ value c x.1 x.2 = (z:ℤ)^2

theorem divisors_bound {n : ℕ} (hn : 0 < n) (hb : n ≤ 2^K) :
    (P.filter (fun p => p.val ∣ n)).card ≤ K := by
  have hh : (P.filter (fun p => p.val ∣ n)).card ≤ n.primeFactors.card := by
    apply card_le_card_of_injOn Subtype.val
    · intro p h
      exact Nat.mem_primeFactors.mpr ⟨p.property.1, (mem_filter.mp h).2, hn.ne'⟩
    · exact fun _ _ _ _ h => Subtype.ext h
  exact hh.trans (card_pow (fun _ h => (Nat.mem_primeFactors.mp h).1)
    ((Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)).trans hb))

theorem layer_detected (ha : Primes A) (hb : Primes B)
    (ha' : D A ≤ 2^J) (hb' : D B ≤ 2^J)
    (he : Fits c J (A,B)) (hk : 2*(5*J) ≤ P.card) :
    (P.card:ℤ)^2 ≤ 4*(layerTest P c (A,B))^2 := by
  obtain ⟨z,hz,h₁,h₂⟩ := he
  have h₃ := divisors_bound (P:=P) (K:=5*J) (Nat.mul_pos (Nat.mul_pos (posD ha) (posD hb)) hz)
    ((Nat.mul_le_mul (Nat.mul_le_mul ha' hb') h₁).trans (by
      rw [← pow_add, ← pow_add, show J+J+3*J=5*J by omega]))
  have hh : layerTest P c (A,B) + ((P.filter fun p => p.val ∣ D A*D B*z).card:ℤ) =
      (P.card:ℤ) := by
    rw [layerTest,←sum_boole,←sum_add_distrib]
    refine (sum_congr rfl (g := fun _ => (1:ℤ)) ?_).trans (by simp)
    intro p _
    change testSymbol p c A B + _ = 1
    rw [test_correct h₂];split <;> simp
  have h' : (P.card:ℤ) ≤ 2 * layerTest P c (A,B) := by omega
  nlinarith [sq_le_sq' (show -(2*layerTest P c (A,B)) ≤ (P.card:ℤ) by omega) h']

theorem moment_count (hs : Sample s U) (ht : Sample t V) (hu : U ≤ 2^J) (hv : V ≤ 2^J)
    (hP : ∀ p ∈ P, p.val ≤ R) (hk : 2*(5*J) ≤ P.card)
    (hf : F ⊆ s ×ˢ t) (he : ∀ x ∈ F, Fits c J x) :
    2*U*V*(F.card*P.card^2) ≤
     4*R*(V^2*(s.card*P.card^2 + s.card^2*(5*J)^2) +
          U^2*(t.card*P.card^2 + t.card^2*(5*J)^2)) := by
  have h₁ : (F.card:ℤ)*P.card^2 ≤ 4*∑ x ∈ F, (layerTest P c x)^2 := by
    rw [mul_sum,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    rintro ⟨A,B⟩ hx
    obtain ⟨ha,hb⟩ := mem_product.mp (hf hx)
    obtain ⟨hA,hA'⟩ := hs _ ha
    obtain ⟨hB,hB'⟩ := ht _ hb
    exact layer_detected hA hB (hA'.trans hu) (hB'.trans hv) (he _ hx) hk
  have h₂ := sum_le_sum_of_subset_of_nonneg (f := fun x => (layerTest P c x)^2)
    hf (fun x _ _ => sq_nonneg _)
  have h₃ := mul_le_mul_of_nonneg_left (h₁.trans
    (mul_le_mul_of_nonneg_left h₂ (by decide : (0:ℤ) ≤ 4)))
      (show 0 ≤ 2*(U:ℤ)*V by positivity)
  rw [mul_left_comm (2*(U:ℤ)*V) 4] at h₃
  have h₄ := cross_moment (few_primes hs hu P) (few_primes ht hv P) hP c U V
  have h₅ := h₃.trans (mul_le_mul_of_nonneg_left h₄ (by decide : (0:ℤ) ≤ 4))
  rw [←mul_assoc (4:ℤ) (R:ℤ)] at h₅
  exact_mod_cast h₅

theorem layer_sieve (hs : Sample s U) (ht : Sample t V)
    (hu : U ≤ 2^J) (hv : V ≤ 2^J) (hu' : 0 < U) (hv' : 0 < V)
    (hP : ∀ p ∈ P, p.val ≤ R) (hr : 0 < R)
    (hf : F ⊆ s ×ˢ t) (he : ∀ x ∈ F, Fits c J x) :
    F.card * P.card^2 ≤ 2*R*((U+V)*P.card^2+2*(U*V)*(5*J)^2) := by
  have h₁ := card_small hs
  have h₂ := card_small ht
  by_cases hk : 2*(5*J) ≤ P.card
  · apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2*U*V)
    apply (moment_count hs ht hu hv hP hk hf he).trans
    calc
      _ ≤ 4*R*(V^2*(U*P.card^2 + U^2*(5*J)^2) +
                U^2*(V*P.card^2 + V^2*(5*J)^2)) := by gcongr
      _ = _ := by ring
  · have hl := card_le_card hf
    rw [card_product] at hl
    calc
      _ ≤ U*V*(2*(5*J))^2 := Nat.mul_le_mul (hl.trans (Nat.mul_le_mul h₁ h₂))
          (Nat.pow_le_pow_left (by omega) 2)
      _ = 2*1*(2*(U*V)*(5*J)^2) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) (Nat.le_add_left _ _)

#print axioms layer_sieve
end E307.PS

