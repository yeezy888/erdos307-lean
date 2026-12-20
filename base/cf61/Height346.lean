import Connector
import Tests

/-! Global height in the 61-prime layer. No unproved coverage hypothesis. -/
namespace E307
open Finset

theorem height346 (P Q : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (hc : (P ∪ Q).card = 61)
    (e : (∑ p ∈ P, 1 / (p : ℚ)) * (∑ q ∈ Q, 1 / (q : ℚ)) = 1) :
    (∏ p ∈ P ∪ Q, p) < 10^346 :=
  CF.height_of_certificates CF.branch0 P Q hp hq hc e

end E307
#print axioms E307.height346
