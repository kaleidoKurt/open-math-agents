import CoreRatio

/-! Independent statement check with the full product of repeated odd prime
powers written literally. The bounded cases include both actual witnesses. -/

def auditRepeatedOdd (n : ℕ) :=
  ∏p∈n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1),p^n.factorization p

example (n m : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧ Erdos1052.IsUnitaryPerfect m ∧
      auditRepeatedOdd n=auditRepeatedOdd m ∧ ∃ k : ℕ, Odd k ∧
        padicValNat 2 m=3*padicValNat 2 n*k) ↔ n=60 ∧ m=87360 := by
  simpa only [auditRepeatedOdd,CorePair.core,←Nat.factorization_def _ Nat.prime_two] using CoreRatio.only_pair n m

example {n m k d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : Erdos1052.IsUnitaryPerfect m) (same : auditRepeatedOdd n = auditRepeatedOdd m)
    (ratio : padicValNat 2 m=padicValNat 2 n*k) (ok : Odd k)
    (prime : d.Prime) (od : Odd d) (dk : d∣k) :
    ordCompl[d] (ordCompl[2] (padicValNat 2 n)) ≤ d-2 := by
  rw [←Nat.factorization_def _ Nat.prime_two] at ratio ⊢
  exact CoreRatio.index_bound hn hm same (by simpa only [Nat.factorization_def _ Nat.prime_two] using ratio) ok prime od dk

#print axioms CoreRatio.triple_multiple
#print axioms CoreRatio.only_pair
#print axioms CoreRatio.index_bound
#print axioms CorePair.ordinary_extension
#print axioms BinaryQuotientIndex.odd_coprime_part_bound
