import Recurrence

namespace E307.Joint
open Finset
set_option maxHeartbeats 4000000

variable {m p x j y : ℕ} {S T : Bag} {t : ℕ × ℕ}

def Left (p x : ℕ) (t : ℕ × ℕ) :=
    p ∣ t.1 → p*(x*t.1+t.2) % (p^2) = t.1 % (p^2)
def Right (p : ℕ) (t : ℕ × ℕ) :=
    p ∣ t.2 → p*t.1 % (p^2) = t.2 % (p^2)
def KeepsP (p : ℕ) (t : ℕ × ℕ) :=
    (t.2^2+t.1^2)%p ≠ (t.1*t.2)%p
def KeepsQ (p y : ℕ) (t : ℕ × ℕ) :=
    ¬p ∣ Qval y t.1

theorem Branch.left (h : Branch x j S T)
    (e : x ≡ y [MOD m]) (u : Agree m (ab x j) t)
    (hp : Nat.Prime p) (hd : p^2 ∣ m) : Left p y t := by
  have a := Nat.ModEq.of_dvd hd u.1
  have b := Nat.ModEq.of_dvd hd u.2
  have c := Nat.ModEq.of_dvd hd e
  intro hpt
  have h0 : p ∣ D S := by
    rw [h.da]
    exact (a.dvd_iff (by simp [sq])).mpr hpt
  have f := lift h.hs hp h0
  rw [h.na, h.da] at f
  exact ((Nat.ModEq.refl p).mul ((c.mul a).add b)).symm.trans (f.trans a)

theorem Branch.right (h : Branch x j S T)
    (u : Agree m (ab x j) t)
    (hp : Nat.Prime p) (hd : p^2 ∣ m) : Right p t := by
  have a := Nat.ModEq.of_dvd hd u.1
  have b := Nat.ModEq.of_dvd hd u.2
  intro hpt
  have hb := (b.dvd_iff (by simp [sq])).mpr hpt
  have h0 : p ∣ D T := by rw [h.db]; exact hb
  have f := lift h.ht hp h0
  rw [h.db] at f
  obtain ⟨k,hk⟩ := hb
  have h1 : p*(ab x j).1 ≡ p*N T [MOD p^2] := by
    rw [← h.nb,hk,show p*(N T+p*k)=p^2*k+p*N T by ring]
    exact Nat.ModEq.modulus_mul_add
  exact ((Nat.ModEq.refl p).mul a).symm.trans (h1.trans (f.trans b))

theorem no_small {u v : ℕ} (hn : Nat.Prime u) (hv : Nat.Prime v) (h : v < u) :
    ¬v ∣ u := by
  intro hf
  exact ((Nat.dvd_prime hn).mp hf).elim hv.ne_one h.ne

theorem Branch.keepsP (h : Branch x j S T)
    (hx : 3 ≤ x) (u : Agree m (ab x j) t)
    (hp : Nat.Prime p) (hs : p ≤ 101) (hd : p ∣ m) : KeepsP p t := by
  have a := Nat.ModEq.of_dvd hd u.1
  have b := Nat.ModEq.of_dvd hd u.2
  intro he
  have f : (ab x j).2^2+(ab x j).1^2 ≡ (ab x j).1*(ab x j).2 [MOD p] :=
    ((b.pow 2).add (a.pow 2)).trans (Nat.ModEq.trans he (a.mul b).symm)
  have g : Pval (ab x j).1 (ab x j).2 + (ab x j).1*(ab x j).2 =
      (ab x j).2^2 + (ab x j).1^2 := by
    unfold Pval
    rw [add_assoc,← Nat.mul_add,Nat.sub_add_cancel (bounds x j).2.2,sq (ab x j).1]
  rw [← g] at f
  have h0 : Pval (ab x j).1 (ab x j).2 ≡ 0 [MOD p] :=
    Nat.ModEq.add_right_cancel (Nat.ModEq.refl ((ab x j).1*(ab x j).2))
      (f.trans (by rw [zero_add]))
  apply no_small h.pp hp (hs.trans_lt (large hx h.hj).1)
  exact Nat.dvd_of_mod_eq_zero (h0.trans (Nat.ModEq.refl _))

theorem Branch.keepsQ (h : Branch x j S T)
    (hx : 3 ≤ x) (e : x ≡ y [MOD m]) (u : Agree m (ab x j) t)
    (hp : Nat.Prime p) (hs : p ≤ 101) (hd : p ∣ m) : KeepsQ p y t := by
  have a := Nat.ModEq.of_dvd hd u.1
  have c := Nat.ModEq.of_dvd hd e
  have f : Qval x (ab x j).1 ≡ Qval y t.1 [MOD p] :=
    ((c.add (Nat.ModEq.refl 1)).mul (a.pow 2)).add (Nat.ModEq.refl 1)
  exact fun he => no_small h.pq hp (hs.trans_lt (large hx h.hj).2) ((f.dvd_iff dvd_rfl).mpr he)

end E307.Joint

