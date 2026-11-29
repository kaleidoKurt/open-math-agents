import VariableCoreComponents
import DistinctOrdinary
import DistinctModFour
import LiftedPrimes

/-!
# Marking full odd components by distinct donors and primes seven modulo eight

A donor is a simple odd prime whose successor shares a prime divisor with
the repeated odd core. Mark every repeated prime power and each donor.
The clean-product and four-shift counts bound the extra marks required to
leave just the ordinary edges `1 + q = 2 * r`. The underlying simple-prime
divisibility and the full-component product use @ubuwaits's decomposition
and @adammcarter's unitary divisor formula.
-/

namespace DistinctDonorCover

open VariableCoreComponents
open LiftedPrimes (part)
open DistinctModFour (donors fourEdges)

def seven (n : ℕ) := (simple n).filter (fun q => q % 8 = 7)

private theorem mersenne_subset (n : ℕ) :
    (simple n).filter (fun q => part q = 1) ⊆ insert 3 (seven n) := by
  intro q hq
  obtain ⟨sq, unit⟩ := Finset.mem_filter.mp hq
  by_cases small : q = 3
  · simp [small]
  have p := mem_simple.mp sq
  have two := p.1.two_le
  let u := (1 + q).factorization 2
  have value : 2 ^ u * part q = 1 + q := Nat.ordProj_mul_ordCompl_eq_self _ _
  rw [unit, mul_one] at value
  have lower : 3 ≤ u := by
    by_contra! low
    interval_cases u <;> norm_num at value <;> omega
  have eight : 8 ∣ 1 + q := value ▸ (Nat.pow_dvd_pow 2 lower)
  exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨sq, by omega⟩)

private theorem short_step {n q : ℕ} (sq : q ∈ simple n) (sr : part q ∈ simple n)
    (not_seven : q ∉ seven n) (not_four : q ∉ fourEdges n) :
    1 + q = 2 * part q := by
  let u := (1 + q).factorization 2
  have value : 2 ^ u * part q = 1 + q := Nat.ordProj_mul_ordCompl_eq_self _ _
  obtain ⟨_, odd⟩ := (mem_simple.mp sq).1.odd_of_ne_two (mem_simple.mp sq).2.1
  have positive : 0 < u := Nat.prime_two.factorization_pos_of_dvd (by omega) (by omega)
  have low : u ≤ 2 := by
    by_contra! high
    have eight : 8 ∣ 1 + q := value ▸ dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 high) _
    exact not_seven (Finset.mem_filter.mpr ⟨sq, by omega⟩)
  have not_two : u ≠ 2 := by
    intro two
    exact not_four (Finset.mem_filter.mpr ⟨sq, sr, by simpa [two] using value.symm⟩)
  have one : u = 1 := by omega
  simpa [one] using value.symm

private theorem large_predecessor {n q : ℕ} (sq : q ∈ simple n) (sr : part q ∈ simple n)
    (not_five : q ≠ 5) (edge : 1 + q = 2 * part q) : 5 < part q := by
  have r := mem_simple.mp sr
  have lower := r.1.two_le
  obtain ⟨_, odd⟩ := r.1.odd_of_ne_two r.2.1
  by_contra! upper
  have five : part q = 5 := by omega
  have nine : q = 9 := by omega
  exact (by decide : ¬Nat.Prime 9) (nine ▸ (mem_simple.mp sq).1)

/-- Full odd vertices can be marked in terms of three distinct-prime counts.
Every remaining vertex is a simple prime of the form `2 * r - 1`, and
different remaining vertices have different predecessors. -/
theorem cover {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∃ E : Finset ℕ, E ⊆ vertices n ∧ marked n ⊆ E ∧
      E.card ≤ (marked n).card + 3 * (donors n).card + 2 * (seven n).card + 5 ∧
      (∀ q ∈ vertices n \ E, q ∈ simple n ∧ part q ∈ simple n ∧
        5 < part q ∧ 5 < q ∧ 1 + q = 2 * part q) ∧
      Set.InjOn part (↑(vertices n \ E) : Set ℕ) := by
  let C := (DistinctOrdinary.clean n).filter (fun q => part q ≠ 1 ∧ ¬(part q).Prime)
  let small := simple n ∩ ({3, 5} : Finset ℕ)
  let L := donors n ∪ C ∪ seven n ∪ fourEdges n ∪ small
  have cs : C ⊆ simple n := (Finset.filter_subset ..).trans (Finset.filter_subset ..)
  have sub : L ⊆ simple n := Finset.union_subset (Finset.union_subset (Finset.union_subset
    (Finset.union_subset (Finset.filter_subset ..) cs) (Finset.filter_subset ..))
    (Finset.filter_subset ..)) Finset.inter_subset_left
  have regular {q : ℕ} (hq : q ∈ vertices n \ (L ∪ marked n)) :
      q ∈ simple n ∧ part q ∈ simple n ∧ 5 < part q ∧ 5 < q ∧ 1 + q = 2 * part q := by
    obtain ⟨v, excluded⟩ := Finset.mem_sdiff.mp hq
    have exclusions : q ∉ donors n ∧ q ∉ C ∧ q ∉ seven n ∧ q ∉ fourEdges n ∧
        q ∉ small ∧ q ∉ marked n := by
      simpa only [L, Finset.mem_union, not_or, and_assoc] using excluded
    obtain ⟨nd, nc, ns, nf, big, ordinary⟩ := exclusions
    have sq : q ∈ simple n := (Finset.mem_union.mp v).resolve_right ordinary
    have clean : q ∈ DistinctOrdinary.clean n := Finset.mem_filter.mpr ⟨sq, by
      by_contra dirty
      exact nd (Finset.mem_filter.mpr ⟨sq, dirty⟩)⟩
    have not_three : q ≠ 3 := fun eq => big (Finset.mem_inter.mpr ⟨sq, by simp [eq]⟩)
    have not_five : q ≠ 5 := fun eq => big (Finset.mem_inter.mpr ⟨sq, by simp [eq]⟩)
    have nonunit : part q ≠ 1 := fun unit =>
      ns ((Finset.mem_insert.mp (mersenne_subset n (Finset.mem_filter.mpr ⟨sq, unit⟩))).resolve_left
        not_three)
    have prime : (part q).Prime := by
      by_contra composite
      exact nc (Finset.mem_filter.mpr ⟨clean, nonunit, composite⟩)
    have sr : part q ∈ simple n := DistinctOrdinary.prime_mem hn clean prime (dvd_refl _)
    have edge := short_step sq sr ns nf
    have lower := large_predecessor sq sr not_five edge
    exact ⟨sq, sr, lower, by omega, edge⟩
  refine ⟨L ∪ marked n, Finset.union_subset_union_left sub, Finset.subset_union_right,
    ?_, fun _ h => regular h, ?_⟩
  · have starts := (Finset.card_le_card (mersenne_subset n)).trans (Finset.card_insert_le _ _)
    have composites : C.card ≤ (donors n).card +
        ((simple n).filter (fun q => part q = 1)).card := DistinctOrdinary.composite_count hn
    have four := DistinctModFour.four_step_bound hn
    have small_count : small.card ≤ 2 := by
      exact (Finset.card_le_card (show small ⊆ ({3, 5} : Finset ℕ) from
        Finset.inter_subset_right)).trans (by decide)
    have a := Finset.card_union_le (donors n) C
    have b := Finset.card_union_le (donors n ∪ C) (seven n)
    have c := Finset.card_union_le (donors n ∪ C ∪ seven n) (fourEdges n)
    have d := Finset.card_union_le (donors n ∪ C ∪ seven n ∪ fourEdges n) small
    have all_marks := Finset.card_union_le L (marked n)
    change L.card ≤ _ at d
    omega
  · intro q hq r hr eq
    have qe := (regular hq).2.2.2.2
    have re := (regular hr).2.2.2.2
    omega

end DistinctDonorCover

#print axioms DistinctDonorCover.cover
