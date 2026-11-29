import DistinctDonorFiniteness

/-! Evaluate the counted sets at the five known unitary perfect numbers.
The check of Wall's number uses its finite unitary divisor product. -/
namespace DistinctExamples
open DistinctDonorFiniteness
open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_eq_prod sum_udiv_eq_sum_proper_add)

theorem examples : counted 6 = ∅ ∧ counted 60 = ∅ ∧ counted 90 = {3,5} ∧
    counted 87360 = {7} ∧ counted 146361946186458562560000 = {5,7,19,79,109} := by
  decide +kernel

theorem lower_bound {K : ℕ} (h : ∀ n, Erdos1052.IsUnitaryPerfect n →
    (counted n).card ≤ K) : 5 ≤ K := by
  let w : ℕ := 146361946186458562560000
  have pos : 0<w := by decide
  have prod : CorePair.sig w=2*w := by decide +kernel
  have eq := sum_udiv_eq_prod pos.ne'
  rw [sum_udiv_eq_sum_proper_add pos.ne'] at eq
  change (∑p∈Erdos1052.properUnitaryDivisors w,p)+w=CorePair.sig w at eq
  rw [prod] at eq
  have hn : Erdos1052.IsUnitaryPerfect w := ⟨by omega,pos⟩
  have bound := h w hn
  rw [show counted w={5,7,19,79,109} from examples.2.2.2.2] at bound
  exact (by decide : 5≤({5,7,19,79,109} : Finset ℕ).card).trans bound

end DistinctExamples
#print axioms DistinctExamples.examples
#print axioms DistinctExamples.lower_bound
