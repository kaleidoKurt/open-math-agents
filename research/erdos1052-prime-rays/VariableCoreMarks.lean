import FixedCore128
import VariableCoreComponents

/-!
# Uniform marks on the full odd component set

The marking of the simple odd primes is the `FixedCore128` refinement of
@ubuwaits's registered fixed-core proof. The refinement permits the extra
multiplier 128. The registered source is
https://github.com/lefttosolve2/open-math-agents/blob/fade6238070db1e1b0de55caafac31cde3007464/reductions/Erdos1052.erdos_1052.R2.H2.R3.lean.

Here the additional marks are the complete powers of repeated odd prime
divisors. They account for at most one mark per prime factor of the core,
counted with multiplicity. This makes the exceptional-set bound independent
of the magnitudes of the core primes.
-/

namespace VariableCoreMarks

open ArithmeticFunction VariableCoreComponents

abbrev demand (q : ℕ) := ordCompl[2] (1 + q)

/-- For an actual number, bounded core multiplicity and bounded simple-prime
counts give a uniformly bounded marked subset of the full odd components.
Each unmarked vertex has a distinct simple predecessor with multiplier 2, 8
or 128. -/
theorem cover {n H A B : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (core_le : cardFactors (CorePair.core n) ≤ H)
    (starts : ((simple n).filter (fun q => demand q = 1)).card ≤ A)
    (large : ((simple n).filter (fun q => demand q ∈ simple n ∧ 32 ∣ 1 + q ∧
      q + 1 ≠ 128 * demand q)).card ≤ B) :
    ∃ E : Finset ℕ, E ⊆ vertices n ∧ marked n ⊆ E ∧
      E.card ≤ 5 * H + 2 * A + B + 14 ∧
      (∀ q ∈ vertices n \ E, demand q ∈ vertices n ∧ FixedCore128.PrimeStep q (demand q)) ∧
      Set.InjOn demand (↑(vertices n \ E) : Set ℕ) := by
  have hc : CorePair.core n ≠ 0 :=
    OMA.R_Erdos1052_erdos_1052_R2.ppart_ne_zero
      (S := bases n) (n := n) (Finset.filter_subset ..)
  obtain ⟨E, sub, size, step, inj⟩ := FixedCore128.mark_cover hc
    (fun _ h => (mem_simple.mp h).1) (simple_avoids_core n)
    (simple_odd_demand_dvd hn) starts large
  have regular : vertices n \ (E ∪ marked n) ⊆ simple n \ E := by
    intro q h
    obtain ⟨member, outside⟩ := Finset.mem_sdiff.mp h
    exact Finset.mem_sdiff.mpr
      ⟨(Finset.mem_union.mp member).resolve_right (fun m => outside (Finset.mem_union_right _ m)),
        fun m => outside (Finset.mem_union_left _ m)⟩
  refine ⟨E ∪ marked n, Finset.union_subset_union_left sub, Finset.subset_union_right, ?_, ?_,
    inj.mono regular⟩
  · have composite : (marked n).card ≤ cardFactors (CorePair.core n) := marked_card_le n
    have three : (CorePair.core n).factorization 3 ≤ cardFactors (CorePair.core n) := by
      rw [← Nat.primeFactorsList_count_eq, cardFactors_apply]
      exact List.count_le_length
    have union_bound := Finset.card_union_le E (marked n)
    omega
  · intro q hq
    obtain ⟨predecessor, prime_step⟩ := step q (regular hq)
    exact ⟨Finset.mem_union_left _ predecessor, prime_step⟩

end VariableCoreMarks

#print axioms VariableCoreMarks.cover
