import Mathlib

/-! The counting and group-action steps in the ordered-pencil argument. -/

namespace PencilFrames

/-- A frame with trivial pointwise stabilizer identifies a group element.
    This applies to an ordered triple of distinct points of a projective line. -/
theorem recover_product {G X I : Type*} [Group G] [MulAction G X]
    (frame : I → X)
    (determines : ∀ f h : G, (∀ i, f • frame i = h • frame i) → f = h)
    (g row col : G) (maps : ∀ i, g • (row • frame i) = col • frame i) :
    g*row = col := by
  apply determines
  simpa only [mul_smul] using maps

/-- The first point of a frame recovers its index, even if the other two
    points were chosen using a global offset pattern. -/
theorem frame_injective {G X U : Type*} [Group G] [MulAction G X]
    (first : X) (lab : U → X) (frame : U → G)
    (hinj : Function.Injective lab) (h : ∀ u, frame u • first = lab u) :
    Function.Injective frame := by
  intro u v heq
  apply hinj
  rw [← h u, ← h v, heq]

/-- The sum of two consecutive cyclic gaps is twice the one-gap total. -/
theorem two_gap_sum {I : Type*} [Fintype I] (s : Equiv.Perm I) (gap : I → ℕ) :
    (∑ i, (gap i + gap (s i))) = 2 * ∑ i, gap i := by
  rw [Finset.sum_add_distrib, Equiv.sum_comp s gap, two_mul]

/-- With at most n labels on either circle, the two-gap totals on both circles
    sum to at most 4n. This bounds the number of discarded starting matches. -/
theorem bad_starts {I : Type*} [DecidableEq I] (s : Finset I)
    (a b : I → ℕ) (K n : ℕ)
    (budget : ∑ i ∈ s, (a i+b i) ≤ 4*n) :
    (s.filter (fun i => K < a i ∨ K < b i)).card * K ≤ 4*n := by
  let bad := s.filter (fun i => K < a i ∨ K < b i)
  change bad.card * K ≤ 4*n
  calc
    bad.card * K = ∑ _ ∈ bad, K := by simp
    _ ≤ ∑ i ∈ bad, (a i+b i) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := (Finset.mem_filter.mp (show i ∈ s.filter _ from hi)).2
      omega
    _ ≤ ∑ i ∈ s, (a i+b i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by simp)
    _ ≤ 4*n := budget

/-- Distinct lines traced by two different cubics are identified by a
    two-element subset of their at most nine common points. -/
theorem common_pair_bound {L X : Type*} [DecidableEq X] (lines : Finset L)
    (common : Finset X) (pick : L → Finset X)
    (subset : ∀ l ∈ lines, pick l ⊆ common)
    (two : ∀ l ∈ lines, (pick l).card = 2)
    (uniqueLine : (lines : Set L).InjOn pick) (nine : common.card ≤ 9) :
    lines.card ≤ 36 := by
  have m : Set.MapsTo pick (lines : Set L) ((common.powersetCard 2 : Finset _) : Set _) := by
    intro l hl
    exact Finset.mem_powersetCard.mpr ⟨subset l hl, two l hl⟩
  calc
    lines.card ≤ (common.powersetCard 2).card := Finset.card_le_card_of_injOn pick m uniqueLine
    _ = common.card.choose 2 := Finset.card_powersetCard _ _
    _ ≤ (9 : ℕ).choose 2 := Nat.choose_le_choose 2 nine
    _ = 36 := by decide

/-- Six exceptional rows and six matches in every other row bound the
    total number of matched lines on one cubic. -/
theorem cubic_rows {R : Type*} [DecidableEq R] (rows exceptional : Finset R)
    (deg : R → ℕ) (n : ℕ) (nr : rows.card ≤ n) (ne : exceptional.card ≤ 6)
    (small : ∀ r ∈ rows, r ∉ exceptional → deg r ≤ 6)
    (large : ∀ r ∈ rows, deg r ≤ n) :
    ∑ r ∈ rows, deg r ≤ 12*n := by
  have pointwise (r) (hr : r ∈ rows) :
      deg r ≤ 6 + (if r ∈ exceptional then n else 0) := by
    by_cases h : r ∈ exceptional
    · simp [h]; exact (large r hr).trans (Nat.le_add_left _ _)
    · simpa [h] using small r hr h
  calc
    ∑ r ∈ rows, deg r ≤ ∑ r ∈ rows, (6 + if r ∈ exceptional then n else 0) :=
      Finset.sum_le_sum pointwise
    _ = rows.card*6 + (rows.filter (· ∈ exceptional)).card*n := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp
    _ ≤ n*6 + 6*n := by
      have sub : rows.filter (· ∈ exceptional) ⊆ exceptional :=
        fun _ h => (Finset.mem_filter.mp h).2
      exact Nat.add_le_add (Nat.mul_le_mul_right 6 nr)
        (Nat.mul_le_mul_right n ((Finset.card_le_card sub).trans ne))
    _ = 12*n := by omega

/-- The cusp-pencil example realizes the coincident-center exception. -/
theorem cusp_chord (a b c : ℝ) :
    (b-a)*(c^3-a^3) - (c-a)*(b^3-a^3) =
    (b-a)*(c-a)*(c-b)*(a+b+c) := by ring

end PencilFrames

#print axioms PencilFrames.recover_product
#print axioms PencilFrames.frame_injective
#print axioms PencilFrames.two_gap_sum
#print axioms PencilFrames.bad_starts
#print axioms PencilFrames.common_pair_bound
#print axioms PencilFrames.cubic_rows
#print axioms PencilFrames.cusp_chord
