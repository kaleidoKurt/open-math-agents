import VariableCoreFiniteness
import VariableCoreCandidates

/-! Original-problem audit using its own predicate, literal prime powers,
and the congruence modulo eight. -/
private def repeatedOdd (n : ℕ) :=
  ∏p∈n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1),p^n.factorization p
private def ordinarySeven (n : ℕ) :=
  n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p=1 ∧ p%8=7)

private theorem seven_eq (n : ℕ) : ordinarySeven n=(VariableCoreComponents.simple n).filter (fun p=>p%8=7) := by
  ext p
  simp only [ordinarySeven,VariableCoreComponents.simple,Finset.mem_filter,and_assoc]

example : (type_of% @_root_.Erdos1052.erdos_1052) ↔
    ∃K : ℕ,∀n,Erdos1052.IsUnitaryPerfect n →
      (repeatedOdd n).primeFactorsList.length+(ordinarySeven n).card≤K := by
  simpa only [seven_eq,repeatedOdd,CorePair.core] using VariableCoreFiniteness.seven_iff

example (H J : ℕ) : {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧
    (repeatedOdd n).primeFactorsList.length≤H ∧ (ordinarySeven n).card≤J}.Finite := by
  simpa only [seven_eq,repeatedOdd,CorePair.core] using VariableCoreFiniteness.finite_seven H J

#print axioms VariableCoreFiniteness.root_iff
#print axioms VariableCoreFiniteness.finite_family
#print axioms VariableCoreFiniteness.seven_iff
#print axioms VariableCoreFiniteness.finite_seven
#print axioms VariableCoreMarks.cover
#print axioms VariableCoreComponents.inverse_balance
#print axioms VariableCoreComponents.marked_card_twice_le
#print axioms VariableExponentFinite.size
#print axioms VariableExponentFinite.fixed
#print axioms FixedCore128.witness_interval
#print axioms LiftedPrimes.pointwise_count
#print axioms VariableCoreCandidates.prescribed
#print axioms VariableCoreCandidates.unbounded_sevens
#print axioms VariableCoreCandidates.simple_of_cube_factor
#print axioms VariableCoreCandidates.count_if_realized
#print axioms VariableCoreCandidates.no_even_power
