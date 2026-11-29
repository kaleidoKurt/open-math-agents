import SplitBudgetFloor
import SmallBinaryExclusion

/-! An unconditional lower bound for the number of factors of five
supplied by the ordinary primes descended from the binary seed. -/
namespace FiveRemainder

theorem unconditional_floor {n : ℕ} {F G : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (el : 2<n.factorization 5) (he : n.factorization 5%4=2) (b : TwoSeed.Budget n F G) :
    26 ≤ TwoSeed.units 5 F :=
  SplitBudgetFloor.budget_floor hn hs el he (binary_at_least_42 hn hs el he) b

end FiveRemainder

#print axioms FiveRemainder.unconditional_floor
