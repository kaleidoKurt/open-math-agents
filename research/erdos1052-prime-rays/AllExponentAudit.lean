import CoreAllExponents

/-! Restatements using a literal product, the original predicate, prime
divisibility and the ordinary 2-adic valuation. -/
private def oddRepeated (n : ℕ) :=
  ∏ p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p

example (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
    (ordCompl[2] (padicValNat 2 n)).primeFactorsList.length≤2*(oddRepeated n).primeFactorsList.length+2 := by
  simpa only [←Nat.factorization_def _ Nat.prime_two,oddRepeated,CorePair.core] using CoreAllExponents.count hn

example : (type_of% @_root_.Erdos1052.erdos_1052) ↔
    (∃ B : ℕ,∀n,Erdos1052.IsUnitaryPerfect n → oddRepeated n≤B) ∧
    (∀c : ℕ,∃H P : ℕ,∀n : ℕ,(Erdos1052.IsUnitaryPerfect n ∧ oddRepeated n=c) →
      padicValNat 2 (padicValNat 2 n)≤H ∧ (∀p : ℕ,p.Prime → p≠2 → p∣padicValNat 2 n → p≤P)) := by
  simpa only [CoreSizeCriterion.exponent_bounds,CoreSizeCriterion.numbers,Set.mem_ofPred_eq,
    oddRepeated,CorePair.core,←Nat.factorization_def _ Nat.prime_two] using CoreAllExponents.root_iff

#print axioms CoreAllExponents.count
#print axioms CoreAllExponents.divisor_count
#print axioms CoreAllExponents.fixed_iff
#print axioms CoreAllExponents.root_iff
#print axioms SmallEvenOmega.small_even
#print axioms CubicCoreCharge.valuation_bound
#print axioms CubicCoreCharge.exceptional_shape
#print axioms CubicCoreCharge.attained
#print axioms OddCoreOmega.complete_budget
#print axioms Sparse1052.OddResidue.two_count_of_perfect
