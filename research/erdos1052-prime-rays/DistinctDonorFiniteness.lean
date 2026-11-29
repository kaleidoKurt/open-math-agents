import DistinctDonorCover
import VariableExponentFinite
import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3

/-! Finiteness when only a bounded number of distinct odd prime divisors
meet one of three explicit conditions. The ordinary prime chains and the
interval argument build on @ubuwaits. See also @yuka30240's count of
chain starts, the prefix gap of PR 47198 and @tctx's fixed-core width work.
@adammcarter supplied the unitary divisor product. @Salofe previously
proved finiteness for bounded binary exponent or bounded total prime count. -/
namespace DistinctDonorFiniteness

open VariableCoreComponents
open DistinctModFour (donors)
open DistinctDonorCover (seven)
open LiftedPrimes (part)

/-- One set of distinct odd prime divisors. A donor in residue class seven
is counted only once. -/
def counted (n : ℕ) : Finset ℕ := bases n ∪ donors n ∪ seven n

theorem mem_counted {n p : ℕ} : p ∈ counted n ↔
    p.Prime ∧ p ≠ 2 ∧ (2 ≤ n.factorization p ∨
      n.factorization p = 1 ∧ (¬(1+p).Coprime (CorePair.core n) ∨ p%8=7)) := by
  simp only [counted, Finset.mem_union, DistinctModFour.donors, DistinctDonorCover.seven,
    Finset.mem_filter, mem_simple, mem_bases]
  tauto

private theorem mark_bound {n K : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hk : (counted n).card ≤ K) :
    ∃ E : Finset ℕ, E ⊆ vertices n ∧ E.card ≤ 6*K+5 ∧
      (∀ q ∈ vertices n \ E, part q ∈ vertices n ∧ (part q).Prime ∧
        5 < part q ∧ q.Prime ∧ 5 < q ∧ (q+1=2*part q ∨ q+1=8*part q)) ∧
      Set.InjOn part (↑(vertices n \ E) : Set ℕ) := by
  have b : bases n ⊆ counted n := Finset.subset_union_left.trans Finset.subset_union_left
  have d : donors n ⊆ counted n := Finset.subset_union_right.trans Finset.subset_union_left
  have s : seven n ⊆ counted n := Finset.subset_union_right
  have hb : (marked n).card ≤ K := Finset.card_image_le.trans ((Finset.card_le_card b).trans hk)
  have hd := (Finset.card_le_card d).trans hk
  have hs := (Finset.card_le_card s).trans hk
  obtain ⟨E,sub,_,cap,edges,inj⟩ := DistinctDonorCover.cover hn
  refine ⟨E,sub,by omega,?_,inj⟩
  intro q hq
  obtain ⟨sq,sr,hr,h,eq⟩ := edges q hq
  exact ⟨Finset.mem_union_left _ sr,(mem_simple.mp sr).1,hr,(mem_simple.mp sq).1,h,
    Or.inl (by simpa only [Nat.add_comm 1 q] using eq)⟩

/-- The prime bases and all exponents are free to vary across this family. -/
theorem finite_count (K : ℕ) : {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧
    (counted n).card ≤ K}.Finite := by
  classical
  let P (a : ℕ) (E : Finset ℕ) : Prop := E.card ≤ 6*K+5 ∧
    ∃ n, Erdos1052.IsUnitaryPerfect n ∧ n.factorization 2=a ∧ E⊆vertices n ∧
      (∀ q ∈ vertices n \ E, part q ∈ vertices n ∧ (part q).Prime ∧ 5<part q ∧
        q.Prime ∧ 5<q ∧ (q+1=2*part q ∨ q+1=8*part q)) ∧
      Set.InjOn part (↑(vertices n \ E) : Set ℕ)
  have finite := OMA.R_Erdos1052_erdos_1052_R2_H2_R3.finite_of_mark_intervals P (fun _ _ h=>h.1) (by
    intro M
    obtain ⟨L,A,ml,hit⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R3.forces_mark (6*K+5) M (1/2) (by norm_num)
    refine ⟨L,A,ml,?_⟩
    rintro _ E ⟨cap,n,hn,rfl,sub,edges,inj⟩ ha
    exact hit _ _ E part sub cap edges inj (inverse_balance hn) ha)
  apply (finite.biUnion (fun a _=>VariableExponentFinite.fixed a)).subset
  rintro n ⟨hn,hk⟩
  obtain ⟨E,sub,cap,edges,inj⟩ := mark_bound hn hk
  exact Set.mem_iUnion.mpr ⟨n.factorization 2,Set.mem_iUnion.mpr
    ⟨⟨E,cap,n,hn,rfl,sub,edges,inj⟩,hn,rfl⟩⟩

/-- The original conjecture now asks for a uniform bound on the size of an
explicit subset of the distinct odd prime divisors of each actual number. -/
theorem root_iff : (type_of% @_root_.Erdos1052.erdos_1052) ↔
    ∃ K : ℕ, ∀ n, Erdos1052.IsUnitaryPerfect n → (counted n).card ≤ K := by
  constructor
  · intro finite
    obtain ⟨K,bound⟩ := (finite.image (fun n=>(counted n).card)).bddAbove
    exact ⟨K,fun n hn=>bound ⟨n,hn,rfl⟩⟩
  · rintro ⟨K,bound⟩
    exact (finite_count K).subset (fun n hn=>⟨hn,bound n hn⟩)

theorem bounded_by_multiplicity {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (counted n).card ≤ 2*(CorePair.core n).primeFactorsList.length + (seven n).card := by
  have repeats : (bases n).card ≤ (CorePair.core n).primeFactorsList.length := by
    have sub : bases n ⊆ n.primeFactors := Finset.filter_subset ..
    have exactBases : (CorePair.core n).primeFactors=bases n :=
      OMA.R_Erdos1052_erdos_1052_R2.primeFactors_ppart sub
    have bound := marked_card_twice_le n
    rw [marked_card,exactBases] at bound
    omega
  have d := DistinctModFour.donors_le hn
  rw [ArithmeticFunction.cardFactors_apply] at d
  have u := Finset.card_union_le (bases n) (donors n)
  have v := Finset.card_union_le (bases n ∪ donors n) (seven n)
  change (bases n ∪ donors n ∪ seven n).card ≤ _
  omega

end DistinctDonorFiniteness

#print axioms DistinctDonorFiniteness.mem_counted
#print axioms DistinctDonorFiniteness.finite_count
#print axioms DistinctDonorFiniteness.root_iff
#print axioms DistinctDonorFiniteness.bounded_by_multiplicity
