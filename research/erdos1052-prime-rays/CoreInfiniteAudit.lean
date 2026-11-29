import CoreInfiniteWitness
import CoreDyadicCharge
import BinaryDyadicPrimes

/-! Check the original problem and public claims at their literal types. -/
private def repeatedOdd (n : ℕ) :=
  ∏p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p

example : (¬(type_of% @_root_.Erdos1052.erdos_1052)) ↔
    (∀B : ℕ,∃n,Erdos1052.IsUnitaryPerfect n ∧ B<repeatedOdd n) ∨
    (∃c : ℕ,(∀H : ℕ,∃n,Erdos1052.IsUnitaryPerfect n ∧ repeatedOdd n=c ∧
      H<padicValNat 2 (padicValNat 2 n)) ∨ CoreInfiniteWitness.repeated_prime c) := by
  simpa only [CoreSizeCriterion.numbers,Set.mem_ofPred_eq,CoreInfiniteSeeds.scale,CoreInfiniteSeeds.expTwo,
    repeatedOdd,CorePair.core,←Nat.factorization_def _ Nat.prime_two,exists_prop,and_assoc] using
    CoreInfiniteWitness.root_failure

example : Erdos1052.IsUnitaryPerfect 90 ∧ repeatedOdd 90=9 ∧
    (∀a : ℕ,0<a → 3∣CoreNormalForm.evaluate 9 false (2^a+1)) :=
  ⟨CoreDyadicCharge.nine_small.1,CoreDyadicCharge.nine_small.2.1,fun _ ha=>CoreDyadicCharge.nine_every_seed ha⟩

#print axioms CoreInfiniteWitness.root_failure
#print axioms CoreInfiniteWitness.fixed_iff
#print axioms CoreInfiniteWitness.sources
#print axioms CorePetals.extract
#print axioms BinarySeedCoprime.quotient_coprime
#print axioms BinaryDyadicPrimes.different_scales
#print axioms BinaryDyadicPrimes.large_divisor
#print axioms CoreCommonCharge.common_normalized_prime
#print axioms CoreCommonCharge.exact_charge
#print axioms CoreCommonCharge.dichotomy
#print axioms CoreCommonCharge.odd_antichain
#print axioms CoreDyadicCharge.fixed_charge
#print axioms CoreDyadicCharge.nine_every_seed
#print axioms CoreDyadicCharge.fermat_reconvergence
#print axioms CoreDyadicCharge.nine_small
