import DistinctOne
import VariableCoreCandidates

/-! An independent statement using only divisors of the original number.
The predicate below tests whether a repeated odd prime divides the
successor of a simple divisor. There is no multiplicity in its count. -/
namespace DistinctDonorAudit

open VariableCoreComponents
open DistinctDonorFiniteness

def divisors (n : ℕ) := n.primeFactors.filter (fun p => p≠2 ∧
  (2≤n.factorization p ∨ n.factorization p=1 ∧
    (p%8=7 ∨ ∃ r ∈ n.primeFactors, r≠2 ∧ 2≤n.factorization r ∧ r∣p+1)))

theorem actual (n : ℕ) : divisors n=counted n := by
  have sub : bases n⊆n.primeFactors := Finset.filter_subset ..
  have fb : (CorePair.core n).primeFactors=bases n :=
    OMA.R_Erdos1052_erdos_1052_R2.primeFactors_ppart sub
  have hnz : CorePair.core n≠0 := OMA.R_Erdos1052_erdos_1052_R2.ppart_ne_zero sub
  have shares (p : ℕ) : (¬(1+p).Coprime (CorePair.core n)) ↔
      ∃ r∈n.primeFactors,r≠2 ∧ 2≤n.factorization r ∧ r∣p+1 := by
    rw [Nat.Prime.not_coprime_iff_dvd]
    constructor
    · rintro ⟨r,pr,dp,dc⟩
      have m : r∈bases n := fb ▸ Nat.mem_primeFactors.mpr ⟨pr,dc,hnz⟩
      exact ⟨r,sub m,(mem_bases.mp m).2.1,(mem_bases.mp m).2.2,by simpa [Nat.add_comm] using dp⟩
    · rintro ⟨r,hr,ne,rep,dp⟩
      have m : r∈bases n := mem_bases.mpr ⟨Nat.prime_of_mem_primeFactors hr,ne,rep⟩
      exact ⟨r,Nat.prime_of_mem_primeFactors hr,by simpa [Nat.add_comm] using dp,
        Nat.dvd_of_mem_primeFactors (fb.symm ▸ m)⟩
  ext p
  rw [divisors,Finset.mem_filter,mem_counted,shares]
  constructor
  · rintro ⟨pm,ne,h⟩
    exact ⟨Nat.prime_of_mem_primeFactors pm,ne,h.imp id (fun ⟨e,h⟩=>⟨e,h.symm⟩)⟩
  · rintro ⟨pr,ne,h⟩
    have positive : 0<n.factorization p := by rcases h with high|⟨one,_⟩ <;> omega
    exact ⟨Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr positive.ne',ne,
      h.imp id (fun ⟨e,h⟩=>⟨e,h.symm⟩)⟩

example (K : ℕ) : {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ (divisors n).card≤K}.Finite := by
  simpa only [actual] using finite_count K

example : (type_of% @_root_.Erdos1052.erdos_1052) ↔
    ∃ K : ℕ, ∀ n, Erdos1052.IsUnitaryPerfect n → (divisors n).card≤K := by
  simpa only [actual] using root_iff

example (n : ℕ) : (Erdos1052.IsUnitaryPerfect n ∧ (divisors n).card≤1) ↔
    n=6 ∨ n=60 ∨ n=87360 := by rw [actual]; exact DistinctOne.at_most_one n

theorem cube_obstruction (K : ℕ) : {p : ℕ | p.Prime ∧ p%8=7 ∧
    ∀ n, Erdos1052.IsUnitaryPerfect n → CorePair.core n=p^3 → K≤(divisors n).card}.Infinite := by
  apply (VariableCoreCandidates.unbounded_sevens K).mono
  rintro p ⟨pr,rem,_,lb⟩
  refine ⟨pr,rem,?_⟩
  intro n hn core
  rw [actual]
  exact (lb.trans (VariableCoreCandidates.count_if_realized hn core pr)).trans
    (Finset.card_le_card (show DistinctDonorCover.seven n⊆counted n from Finset.subset_union_right))

end DistinctDonorAudit

#print axioms DistinctDonorAudit.actual
#print axioms DistinctDonorAudit.cube_obstruction
#print axioms DistinctDonorFiniteness.finite_count
#print axioms DistinctDonorFiniteness.root_iff
#print axioms DistinctDonorFiniteness.bounded_by_multiplicity
#print axioms DistinctOne.at_most_one
#print axioms NoDonorClassification.iff_six_or_sixty
#print axioms NoDonorChains.unary
#print axioms NoDonorChains.paths
#print axioms RepeatedSevenProduct.odd_power_bound
#print axioms RepeatedSevenProduct.simple_subset_impossible
#print axioms DistinctDonorCover.cover
#print axioms DistinctModFour.four_step_bound_cases
#print axioms DistinctModFour.four_step_bound
#print axioms DistinctModFour.donors_le
#print axioms DistinctOrdinary.clean_product
#print axioms DistinctOrdinary.prime_mem
#print axioms DistinctOrdinary.ordinary_inj
#print axioms DistinctOrdinary.composite_count
