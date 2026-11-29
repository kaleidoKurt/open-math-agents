import OddFiveTwoSeedSize
import TwoSeedSize

/-! A unitary perfect number whose only repeated odd prime is five has at
least 2067 digits whenever the exponent of five is odd. This combines the
odd-family sieve with the simultaneous two-seed divisor. -/

namespace OddFiveSizeComplete

theorem number_lower_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (ho : Odd (n.factorization 5)) :
    10^2066 < n :=
  OddFiveTwoSeedSize.number_lower_bound hn hs ho (FiveRemainder.two_seed_product hn hs)

end OddFiveSizeComplete
