import Core19
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Finset.Prod

/-!
Certificates for the bipartite edge-deletion problem. Vertices in P and Q
are distinct primes. F is the explicit nonempty set of pairs omitted.
The theorem here is not a solution of Erdős 307.
-/
namespace E307.Graph
open Finset

abbrev Pair := ℕ × ℕ
def denom (z : Pair) := z.1*z.2
def edge (z : Pair) : ℚ := 1 / ((denom z : ℕ) : ℚ)
def total (c : ℕ) (L : List ℕ) := (L.map (fun p => c/p)).sum
def check (c : ℕ) (L : List ℕ) := L.all fun p => decide (0 < p ∧ c % p = 0)

lemma eval {c : ℕ} {L : List ℕ} (h : check c L = true) :
    (c:ℚ) * (L.map (fun p : ℕ => 1/(p:ℚ))).sum = total c L := by
  induction L with
  | nil => simp [total]
  | cons p l ih =>
    simp only [check,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    have hp : 0 < (p:ℚ) := by exact_mod_cast h.1.1
    have hdiv : p ∣ c := Nat.dvd_of_mod_eq_zero h.1.2
    have he : (c:ℚ) * (1/(p:ℚ)) = ((c/p:ℕ):ℚ) := by
      rw [mul_one_div, div_eq_iff hp.ne']
      exact_mod_cast (Nat.div_mul_cancel hdiv).symm
    rw [List.map_cons,List.sum_cons,mul_add,he,ih h.2]
    simp [total]

def Valid (P Q : List ℕ) (F : List Pair) (a b u m k : ℕ) : Prop :=
  (P ++ Q).Nodup ∧ (P ++ Q).all (fun p => decide (Nat.Prime p)) = true ∧
  P.length=u ∧ Q.length=u ∧ F.length=m ∧ F.Nodup ∧
  F.all (fun z => P.contains z.1 && Q.contains z.2) = true ∧
  (P ++ Q).all (fun p => decide ((F.filter (fun z => z.1==p || z.2==p)).length ≤ k)) = true ∧
  0 < a ∧ 0 < b ∧
  check a P=true ∧ check b Q=true ∧ check (a*b) (F.map denom)=true ∧
  total a P * total b Q = a*b + total (a*b) (F.map denom)

instance (P Q : List ℕ) (F : List Pair) (a b u m k : ℕ) :
    Decidable (Valid P Q F a b u m k) := by unfold Valid;infer_instance

def Conclusion (P Q : List ℕ) (F : List Pair) (u m k : ℕ) : Prop :=
  Primes P.toFinset ∧ Primes Q.toFinset ∧ Disjoint P.toFinset Q.toFinset ∧
  P.toFinset.card=u ∧ Q.toFinset.card=u ∧ F.toFinset.card=m ∧
  F.toFinset ⊆ P.toFinset ×ˢ Q.toFinset ∧
  (∀ p ∈ P ++ Q, (F.filter (fun z => z.1==p || z.2==p)).length ≤ k) ∧
  ((P.toFinset ×ˢ Q.toFinset) \ F.toFinset).card = u*u-m ∧
  (∑ z ∈ (P.toFinset ×ˢ Q.toFinset) \ F.toFinset, edge z) = 1

theorem verify {P Q : List ℕ} {F : List Pair} {a b u m k : ℕ}
    (h : Valid P Q F a b u m k) : Conclusion P Q F u m k := by
  obtain ⟨h0,hp,h1,h2,h3,hf,hs,hd,ha,hb,c1,c2,c3,eq⟩ := h
  obtain ⟨hn,hn',hab⟩ := List.nodup_append.mp h0
  have hp' : ∀ p ∈ P ++ Q, Nat.Prime p := by simpa only [List.all_eq_true,decide_eq_true_eq] using hp
  have hA : Primes P.toFinset := fun p hx =>
    hp' _ (List.mem_append.mpr (Or.inl (List.mem_toFinset.mp hx)))
  have hB : Primes Q.toFinset := fun q hx =>
    hp' _ (List.mem_append.mpr (Or.inr (List.mem_toFinset.mp hx)))
  have hD : Disjoint P.toFinset Q.toFinset :=
    disjoint_left.mpr fun _ x y => hab _ (List.mem_toFinset.mp x) _ (List.mem_toFinset.mp y) rfl
  have hsub : F.toFinset ⊆ P.toFinset ×ˢ Q.toFinset := by
    intro z hz
    have ht := List.all_eq_true.mp hs z (List.mem_toFinset.mp hz)
    simpa using ht
  have hdeg : ∀ p ∈ P ++ Q, (F.filter (fun z => z.1==p || z.2==p)).length ≤ k := by
    simpa only [List.all_eq_true,decide_eq_true_eq] using hd
  have hA' := (List.toFinset_card_of_nodup hn).trans h1
  have hB' := (List.toFinset_card_of_nodup hn').trans h2
  have hF' := (List.toFinset_card_of_nodup hf).trans h3
  refine ⟨hA,hB,hD,hA',hB',hF',hsub,hdeg,
    by rw [card_sdiff_of_subset hsub,card_product,hA',hB',hF'],?_⟩
  have he : (∑ z ∈ P.toFinset ×ˢ Q.toFinset, edge z) = mass P.toFinset * mass Q.toFinset := by
    rw [sum_product]
    unfold mass
    rw [sum_mul]
    apply sum_congr rfl
    intro p _
    rw [mul_sum]
    apply sum_congr rfl
    intro q _
    simp [edge,denom,div_eq_mul_inv,mul_comm]
  have ha' : (a:ℚ)*mass P.toFinset=total a P := by
    rw [mass,List.sum_toFinset _ hn]; exact eval c1
  have hb' : (b:ℚ)*mass Q.toFinset=total b Q := by
    rw [mass,List.sum_toFinset _ hn']; exact eval c2
  have hc : (a:ℚ)*(b:ℚ)*(∑ z ∈ F.toFinset, edge z)=total (a*b) (F.map denom) := by
    rw [List.sum_toFinset _ hf,← Nat.cast_mul]
    have hl := eval c3
    rw [List.map_map] at hl
    exact hl
  have hz : (a:ℚ)*(b:ℚ) ≠ 0 := by positivity
  have ht : (a:ℚ)*mass P.toFinset * ((b:ℚ)*mass Q.toFinset) =
      (a:ℚ)*(b:ℚ) + (a:ℚ)*(b:ℚ)*(∑ z ∈ F.toFinset, edge z) := by
    rw [ha',hb',hc]
    exact_mod_cast eq
  have hs0 : mass P.toFinset * mass Q.toFinset = 1 + (∑ z ∈ F.toFinset, edge z) := by
    apply mul_left_cancel₀ hz
    linear_combination ht
  have htt := sum_sdiff hsub (f:=edge)
  rw [he,hs0] at htt
  exact add_right_cancel htt


end E307.Graph
