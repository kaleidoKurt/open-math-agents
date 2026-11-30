import TowerForward
import TowerStructural
import TowerVisitSieve
import TowerShortPath
import TowerFirstPrime

/-! A single explicit prime-index test for the exponent-eleven step of
Erdős 1052, including the configurations with and without 37. -/
namespace OMA.ElevenWhole

theorem parent_iff_prime_bound :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 ↔ boundOnPrimes :=
  conditional_parent structural

theorem original_index {n : ℕ} (actual : Erdos1052.IsUnitaryPerfect n)
    (repeated : ElevenUnitaryWitness.Repeated n) (at3 : n.factorization 3=11)
    (mod16 : padicValNat 2 n%16=8) (high : 262≤padicValNat 2 n)
    (sieved : ElevenOneSeed.Sieve (padicValNat 2 n)) :
    passes (padicValNat 2 n) ∧ ((padicValNat 2 n)/8).Prime :=
  from_unitary structural actual repeated at3 mod16 high sieved

theorem actual_iff {q : ℕ} (pr : q.Prime) (large : 53≤q) :
    passes (8*q) ↔ ∃n : ℕ,Erdos1052.IsUnitaryPerfect n ∧ padicValNat 2 n=8*q ∧
      n.factorization 3=11 ∧ ElevenUnitaryWitness.Repeated n :=
  existence_at_prime structural pr large

theorem witness_size {q : ℕ} (large : 53≤q) (yes : passes (8*q)) :
    2^424≤witness (8*q) ∧ 146361946186458562560000<witness (8*q) := by
  obtain ⟨actual,at2,_,_,_⟩:=witness_of_pass (by omega : 0<8*q) yes
  have exponent : 424≤(witness (8*q)).factorization 2 := by
    rw [Nat.factorization_def _ Nat.prime_two,at2];omega
  have lower:=Nat.le_of_dvd actual.2 ((Nat.prime_two.pow_dvd_iff_le_factorization actual.2.ne').mpr exponent)
  exact ⟨lower,(by decide : 146361946186458562560000 < 2^424).trans_le lower⟩
end OMA.ElevenWhole

#print axioms OMA.ElevenWhole.parent_iff_prime_bound
#print axioms OMA.ElevenWhole.original_index
#print axioms OMA.ElevenWhole.actual_iff
#print axioms OMA.ElevenWhole.witness_size
#print axioms OMA.ElevenWhole.unique_support
#print axioms OMA.ElevenWhole.witness_of_pass
#print axioms OMA.ElevenVisitSieve.whole_prime_fails
#print axioms OMA.ElevenVisitSieve.prime_fails
#print axioms OMA.ElevenVisitSieve.index_multiple_fails
#print axioms OMA.ElevenUnitaryWitness.from_test
#print axioms OMA.ElevenShortPath.short_path
