import CoreSaturation
import CoreRatioDivisors
import CoreMeetObstruction

/-! Cross-check the public pair theorem on an explicit product of the full
repeated odd prime powers and the ordinary 2-adic valuation. -/
private def repeatedOdd (n : ℕ) :=
  ∏p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p

example {n m k d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hm : Erdos1052.IsUnitaryPerfect m)
    (hc : repeatedOdd n=repeatedOdd m) (ok : Odd k) (rel : padicValNat 2 m=padicValNat 2 n*k)
    (pos : 0<padicValNat 2 n) (hd : d∣k) : ∃z,Erdos1052.IsUnitaryPerfect z ∧
    repeatedOdd z=repeatedOdd n ∧ padicValNat 2 z=padicValNat 2 n*d ∧ n∣z ∧ z∣m := by
  simpa only [←Nat.factorization_def _ Nat.prime_two,repeatedOdd,CorePair.core] using
    CoreInterpolation.interpolate hn hm hc (by simpa only [Nat.factorization_def _ Nat.prime_two] using pos)
      (by simpa only [Nat.factorization_def _ Nat.prime_two] using rel) ok hd

#print axioms CoreNormalForm.terminal_test
#print axioms CoreInterpolation.interpolate
#print axioms CoreSaturation.at_smaller_seed
#print axioms CoreSaturation.at_odd_divisor
#print axioms CoreMersennePath.fresh_mersenne
#print axioms CoreRatioDivisors.divisor_prime
#print axioms CoreRatioDivisors.weighted_divisors
#print axioms CoreRatioDivisors.deficient
#print axioms CoreMeetObstruction.model_ledgers
#print axioms CoreMeetObstruction.genuine_equal_abundancy
