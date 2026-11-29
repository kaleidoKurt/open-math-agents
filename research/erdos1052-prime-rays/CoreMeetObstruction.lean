import CoreTerminalTest

/-! Two arithmetic checks on a proposed greatest-common-exponent argument.

`CoreNormalForm.evaluate` implements the decreasing prime-factor descent in
the fixed-core reduction of @ubuwaits. False records its terminal product and
true records the product of all ordinary primes encountered, with multiplicity.
`CorePair.sig` is the unitary divisor sum by the event's product formula.

The first calculation deliberately uses a common multiplier different from
the unitary divisor sum of the core. The second uses the actual divisor sum,
with both endpoint abundancies equal to 4/3. Neither calculation produces two
unitary perfect numbers. Whether two actual solutions force their gcd exponent
to occur remains open in this argument.
-/

namespace CoreMeetObstruction
open CorePair CoreNormalForm

/-- The two factors in the recorded trace or terminal ledger for a chosen common multiplier. -/
def ledger (c U a : ℕ) (record : Bool) :=
  evaluate c record U * evaluate c record (2^a+1)

/-- The two residual seed factors have no common prime factor. Both reach 3
through the shift 11+1, and the exponent-seven factor also goes through 43+1. -/
theorem common_demand :
    Nat.gcd 5 7 = 1 ∧ Nat.gcd 11 43 = 1 ∧
    (2^5+1 : ℕ) = 3*11 ∧ (2^7+1 : ℕ) = 3*43 ∧
    43+1 = 4*11 ∧ 11+1 = 4*3 ∧
    evaluate (3^8) false 11 = 4*3 ∧ evaluate (3^8) false 43 = 16*3 := by
  decide +kernel

/-- The formal multiplier supplies three distinct ordinary primes. Its range
and their terminal product agree with the indicated closed formulas. -/
theorem model_input :
    9010 = 2*5*17*53 ∧ (3^8 : ℕ) < 9010 ∧ 9010 < 2*3^8 ∧
    sig (3^8) = 6562 ∧ 9010 ≠ sig (3^8) ∧
    evaluate (3^8) false 9010 = 2^4*3^6 ∧
    evaluate (3^8) true 9010 = 5*17*53 := by
  decide +kernel

/-- The terminal budgets and the ordinary traces at the two incomparable
exponents, followed by the failure to exhaust the odd core at their gcd. -/
theorem model_ledgers :
    ledger (3^8) 9010 5 false = 2^(5+1)*3^8 ∧
    ledger (3^8) 9010 7 false = 2^(7+1)*3^8 ∧
    ledger (3^8) 9010 5 true = 5*11*17*53 ∧
    ledger (3^8) 9010 7 true = 5*11*17*43*53 ∧
    ledger (3^8) 9010 1 true = 5*17*53 ∧
    ledger (3^8) 9010 1 false = 2^4*3^7 ∧
    ¬ 3^8 ∣ ledger (3^8) 9010 1 false ∧
    3 * ledger (3^8) 9010 1 false = 8*(2^1*3^8) := by
  decide +kernel

/-- Both endpoint traces are squarefree and have at least four ordinary primes. -/
theorem model_supports :
    Squarefree (ledger (3^8) 9010 5 true) ∧ Squarefree (ledger (3^8) 9010 7 true) ∧
    (ledger (3^8) 9010 5 true).primeFactors = {5,11,17,53} ∧
    (ledger (3^8) 9010 7 true).primeFactors = {5,11,17,43,53} := by
  rw [model_ledgers.2.2.1, model_ledgers.2.2.2.1]
  decide +kernel

/-- With the true core sigma*(27)=28, two incomparable exponents give equal
abundancy 4/3. Their gcd exponent gives 16/9. These are the actual canonical
candidates, and their ordinary traces are displayed explicitly. -/
theorem genuine_equal_abundancy :
    sig 27 = 28 ∧ Nat.gcd 3 5 = 1 ∧
    ledger 27 (sig 27) 1 true = 7 ∧
    ledger 27 (sig 27) 3 true = 7 ∧
    ledger 27 (sig 27) 5 true = 7*11 ∧
    candidate 27 1 = 378 ∧ candidate 27 3 = 1512 ∧ candidate 27 5 = 66528 ∧
    3*sig (candidate 27 3) = 4*candidate 27 3 ∧
    3*sig (candidate 27 5) = 4*candidate 27 5 ∧
    9*sig (candidate 27 1) = 16*candidate 27 1 := by
  decide +kernel

#print axioms common_demand
#print axioms model_input
#print axioms model_ledgers
#print axioms model_supports
#print axioms genuine_equal_abundancy
end CoreMeetObstruction
