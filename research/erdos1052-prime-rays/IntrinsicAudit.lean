import IntrinsicPrimeCount
import MersenneSupplierWidth

/-! Literal readback using the registered conjecture and a predicate defined
only on the prime and its successor. -/

def intrinsicAuditCount (v : ℕ) : Prop :=
  ∃ K : ℕ, ∀ n, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun q =>
      let r := ordCompl[2] (1+q)
      let u := (1+q).factorization 2
      (8∣1+q ∧ r=1) ∨
        (r.Prime ∧ v∣1+q ∧ (q%5=r%5 ∧ (q%5=1 ∨ q%5=3)) ∧
          ¬(u%32760=3 ∨ u%32760=7)))).card ≤ K

def intrinsicAuditCore : Prop :=
  ∃ B : ℕ, ∀ n, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)).card →
    (∏p∈n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1),p^n.factorization p) ≤ B

example : (type_of% @_root_.Erdos1052.erdos_1052) ↔
    intrinsicAuditCore ∧ intrinsicAuditCount 32 := IntrinsicPrimeCount.root_iff
example (h : PrimeRayFour.NoOneFive) : (type_of% @_root_.Erdos1052.erdos_1052) ↔
    intrinsicAuditCore ∧ intrinsicAuditCount 512 := IntrinsicPrimeCount.root_iff_512 h

#print axioms IntrinsicPrimeCount.root_iff
#print axioms IntrinsicPrimeCount.root_iff_supply
#print axioms IntrinsicPrimeCount.root_iff_512
#print axioms IntrinsicPrimeCount.root_iff_supply_512
#print axioms MersenneSupplierWidth.infinitely_many
