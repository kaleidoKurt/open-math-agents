import DistinctDonorFiniteness
import NoDonorClassification
import GrahamSquarefree

/-! The first two values of the distinct-prime count admit a complete
classification. The squarefree-odd-part case is S. W. Graham's theorem
as formalized by @adammcarter. -/
namespace DistinctOne

open VariableCoreComponents DistinctDonorFiniteness
open DistinctModFour (donors)
open DistinctDonorCover (seven)

private theorem squarefree_odd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (empty : bases n = ∅) : Squarefree (n / 2^padicValNat 2 n) := by
  have core : CorePair.core n = 1 := by
    change (∏ p ∈ bases n, p ^ n.factorization p) = 1
    rw [empty, Finset.prod_empty]
  have eq := number_simple hn
  rw [core, Nat.mul_one, Nat.factorization_def n Nat.prime_two] at eq
  have quotient : n/2^padicValNat 2 n = ∏ p ∈ simple n, p :=
    Nat.div_eq_of_eq_mul_right (by positivity) (by simpa only [Nat.mul_comm] using eq)
  rw [quotient]
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq ne=>?_)
    (fun p hp=>(mem_simple.mp hp).1.squarefree)
  simp only [←Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (mem_simple.mp hp).1 (mem_simple.mp hq).1).mpr ne

theorem at_most_one (n : ℕ) : (Erdos1052.IsUnitaryPerfect n ∧ (counted n).card≤1) ↔
    n=6 ∨ n=60 ∨ n=87360 := by
  constructor
  · rintro ⟨hn,cap⟩
    by_cases empty : bases n=∅
    · exact graham_H1 n hn (squarefree_odd hn empty)
    obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have pb : p∈counted n := Finset.mem_union_left _ (Finset.mem_union_left _ hp)
    have excludes {q : ℕ} (sq : q∈simple n) (cq : q∈counted n) : False := by
      have eq := Finset.card_le_one.mp cap p pb q cq
      have := (mem_bases.mp hp).2.2
      have := (mem_simple.mp sq).2.2
      subst q
      omega
    have d : donors n = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun q hq =>
      excludes (Finset.mem_filter.mp hq).1 (Finset.mem_union_left _ (Finset.mem_union_right _ hq)))
    have s : seven n = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun q hq =>
      excludes (Finset.mem_filter.mp hq).1 (Finset.mem_union_right _ hq))
    rcases (NoDonorClassification.iff_six_or_sixty n).mp ⟨hn,d,s⟩ with small|small
    · exact Or.inl small
    · exact Or.inr (Or.inl small)
  · rintro (rfl|rfl|rfl)
    · exact ⟨((NoDonorClassification.iff_six_or_sixty 6).mpr (Or.inl rfl)).1,by decide +kernel⟩
    · exact ⟨((NoDonorClassification.iff_six_or_sixty 60).mpr (Or.inr rfl)).1,by decide +kernel⟩
    · exact ⟨((CorePair.classification 60 87360).mpr ⟨rfl,rfl⟩).2.1,by decide +kernel⟩

end DistinctOne

#print axioms DistinctOne.at_most_one
