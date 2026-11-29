import FourBinaryBeyond
import FourBinaryLowerPublic

/-! The original-number corollary for exponents of five congruent to four modulo
eight after Wall's example. The lower bound of 43 uses the forced 313, 157 and 79.
The remaining interval uses the binary seed alone. -/
namespace FourBinaryBeyond

theorem binary_at_least_421 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (large : 4 < n.factorization 5) (four : n.factorization 5 % 8 = 4) :
    421 ≤ padicValNat 2 n := by
  have low := FourBinaryLower.binary_at_least_43 hn hs large four
  rcases binary_gap hn hs with h | h
  · omega
  · exact h

end FourBinaryBeyond

/-- info: 'FourBinaryBeyond.binary_at_least_421' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FourBinaryBeyond.binary_at_least_421
