import BinaryFloorMagnitude
import FourBinaryBeyond
import SmallBinaryExclusion
import FiveAdjacent

/-! A necessary size for the case where the exponent of five exceeds two
and is twice an odd number. The general binary gap improves the lower
bound of 42 for this branch. Both seed factors remain in the divisor. -/
namespace TwiceOddMagnitude

set_option exponentiation.threshold 4000 in
theorem number_digits {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (el : 2<n.factorization 5) (he : n.factorization 5%4=2) : 10^1430<n := by
  have a42 := FiveRemainder.binary_at_least_42 hn hs el he
  have al := (FourBinaryBeyond.binary_gap hn hs).resolve_left (by omega)
  have fl := FiveAdjacent.lower_bound hn hs he el
  have five := Nat.pow_le_pow_right (by decide : 0<5) fl
  have half : (1+5^842)/2 ≤ (1+5^(n.factorization 5))/2 :=
    Nat.div_le_div_right (Nat.add_le_add_left five 1)
  have comp := Nat.mul_le_mul (Nat.mul_le_mul (BinaryFloorMagnitude.binary_lower421 al) five) half
  have exactLow : 10^1430<(2^422*((2^422+1)/5)*5^842*((1+5^842)/2) : ℕ) := by decide +kernel
  apply exactLow.trans_le (comp.trans ?_)
  have low := Nat.le_of_dvd hn.2 (FiveRemainder.two_seed_product hn hs)
  simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using low

end TwiceOddMagnitude
#print axioms TwiceOddMagnitude.number_digits
