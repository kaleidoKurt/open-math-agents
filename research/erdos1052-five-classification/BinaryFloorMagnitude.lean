import FourSeedMagnitude
import FiveFourSmallFactors
import TwoSeedSize

/-! The binary factor reaches its minimum over indices at least 421 at 422.
The prime-divisor exclusions for the odd quarter of the five-exponent then
give a separate numerical bound at every admissible exponent above 556. -/
namespace BinaryFloorMagnitude

set_option exponentiation.threshold 4000
set_option maxRecDepth 4000

theorem binary_lower421 {a : ℕ} (ha : 421≤a) :
    2^422*((2^422+1)/5) ≤ 2^a*((2^a+1)/5^((2^a+1).factorization 5)) := by
  by_cases large : 427≤a
  · exact FourSeedMagnitude.binary_lower_from (by decide) (by decide +kernel) large
  · have cases : a=421 ∨ a=422 ∨ a=423 ∨ a=424 ∨ a=425 ∨ a=426 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rw [BinaryFiveValuation.exact_valuation] <;> decide +kernel

theorem above_556 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (ha : 421≤padicValNat 2 n) (he : n.factorization 5%8=4)
    (el : 628≤n.factorization 5) : 10^1135<n := by
  have five := Nat.pow_le_pow_right (by decide : 0<5) el
  have half : (1+5^628)/2 ≤ (1+5^(n.factorization 5))/2 :=
    Nat.div_le_div_right (Nat.add_le_add_left five 1)
  have comp := Nat.mul_le_mul_right 12403 (Nat.mul_le_mul (Nat.mul_le_mul (binary_lower421 ha) five) half)
  have exactLow : 10^1135<(2^422*((2^422+1)/5)*5^628*((1+5^628)/2)*12403 : ℕ) := by decide +kernel
  apply exactLow.trans_le (comp.trans ?_)
  have low := Nat.le_of_dvd hn.2 (FiveRemainder.augmented_seed_product hn hs he)
  simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using low

end BinaryFloorMagnitude
#print axioms BinaryFloorMagnitude.binary_lower421
#print axioms BinaryFloorMagnitude.above_556
