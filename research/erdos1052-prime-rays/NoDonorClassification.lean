import NoDonorChains
import RepeatedSevenProduct

/-!
# The unitary perfect numbers with no donors and no simple prime seven modulo eight

The simple odd primes lie on one of two explicitly bounded paths. The
five-prime path gives a total unitary-divisor ratio at most `144 / 73 < 2`
when the exponent of two is at least five. The three-prime path conflicts
with @ubuwaits's lower bound of four simple odd primes at that exponent.
The same registered reduction classifies the smaller binary exponents.
https://github.com/lefttosolve2/open-math-agents/blob/dfe8c549a836d3762e6802898e2c811c2b1eb417/reductions/Erdos1052.erdos_1052.R2.lean
-/

namespace NoDonorClassification

open VariableCoreComponents
open DistinctModFour (donors)
open DistinctDonorCover (seven)
open OMA.R_Erdos1052_erdos_1052_R2 (many_simple_primes small_two_exponent)

/-- The classification allows arbitrary repeated odd prime powers. -/
theorem iff_six_or_sixty (n : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧ donors n = ∅ ∧ seven n = ∅) ↔
    n = 6 ∨ n = 60 := by
  constructor
  · rintro ⟨perfect, no_donor, no_seven⟩
    by_cases high : 5 ≤ n.factorization 2
    · rcases NoDonorChains.paths perfect no_donor no_seven with path | path
      · exact (RepeatedSevenProduct.simple_subset_impossible perfect high path).elim
      · have lower : 4 ≤ (simple n).card := many_simple_primes perfect high
        have upper := Finset.card_le_card path
        have size : ({3, 11, 43} : Finset ℕ).card = 3 := by decide
        omega
    · rcases small_two_exponent perfect (by omega) with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · have five : 5 ∈ donors 90 := by decide +kernel
        simp [no_donor] at five
  · rintro (rfl | rfl)
    · exact ⟨Erdos1052.isUnitaryPerfect_6, by decide +kernel, by decide +kernel⟩
    · exact ⟨Erdos1052.isUnitaryPerfect_60, by decide +kernel, by decide +kernel⟩

end NoDonorClassification

#print axioms NoDonorClassification.iff_six_or_sixty
