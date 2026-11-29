import OMAReductions.R_Erdos101_erdos_101_R1
import Mathlib

/-! Finite counting and group identities used in the partial group-table route to
Erdős 101. The geometric extraction hypothesis is explicit in the last theorem. -/
namespace Erdos101TableCapture

open EuclideanGeometry MvPolynomial
open scoped Classical Finset
noncomputable section

/-- Two rectangles with three equal ordered corners have the same last corner. -/
theorem rectangle_completion {G : Type*} [Group G] {a b c d a' b' c' d' : G}
    (h00 : a*c = a'*c') (h01 : a*d = a'*d') (h10 : b*c = b'*c') :
    b*d = b'*d' := by
  calc
    b*d = (b*c) * (a*c)⁻¹ * (a*d) := by group
    _ = (b'*c') * (a'*c')⁻¹ * (a'*d') := by rw [h00, h01, h10]
    _ = b'*d' := by group

/-- A grid is recorded by its row key and column anchor. All grids with one
key have the same curve. A key on a curve outside the rich list accounts for
at most m records. The conclusion counts original records on one rich curve. -/
theorem many_records_on_one_curve {Key Mark Curve : Type*}
    [DecidableEq Key] [DecidableEq Mark] [DecidableEq Curve]
    (E : Finset (Key × Mark)) (keys : Finset Key) (curve : Key → Curve)
    (rich : Finset Curve) (m r : ℕ) (hkeys : ∀ e ∈ E, e.1 ∈ keys)
    (hthin : ∀ k ∈ keys, curve k ∉ rich → (E.filter (fun e => e.1 = k)).card ≤ m)
    (hsize : keys.card * m + rich.card * r < E.card) :
    ∃ C ∈ rich, r < (E.filter (fun e => curve e.1 = C)).card := by
  classical
  by_contra! h
  let thin (k : Key) : Finset (Key × Mark) :=
    if curve k ∈ rich then ∅ else E.filter (fun e => e.1 = k)
  let thick (C : Curve) := E.filter (fun e => curve e.1 = C)
  have small (k : Key) (hk : k ∈ keys) : (thin k).card ≤ m := by
    by_cases hc : curve k ∈ rich
    · simp [thin, hc]
    · simpa [thin, hc] using hthin k hk hc
  have cover : E ⊆ keys.biUnion thin ∪ rich.biUnion thick := by
    intro e he
    by_cases hc : curve e.1 ∈ rich
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨curve e.1, hc, Finset.mem_filter.mpr ⟨he, rfl⟩⟩)
    · apply Finset.mem_union_left
      exact Finset.mem_biUnion.mpr ⟨e.1, hkeys e he, by simp [thin, hc, he]⟩
  have bound := (Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add (Finset.card_biUnion_le_card_mul keys thin m small)
      (Finset.card_biUnion_le_card_mul rich thick r h)))
  exact (Nat.not_lt_of_ge bound) hsize

/-- Quadratically many ordered pairs with first mark on F force linearly
many distinct marked zeros. No incidence or group hypothesis enters here. -/
theorem many_marked_zeros {S T : Finset ℝ²} (E : Finset (ℝ² × ℝ²))
    (F : MvPolynomial (Fin 2) ℝ) (c : ℝ) (hn : 0 < S.card)
    (hsub : E ⊆ T ×ˢ S) (hzero : ∀ e ∈ E, eval (fun i => e.1 i) F = 0)
    (hsize : c * (S.card : ℝ)^2 ≤ E.card) :
    c * S.card ≤ (T.filter (fun p => eval (fun i => p i) F = 0)).card := by
  classical
  let marks := T.filter (fun p => eval (fun i => p i) F = 0)
  have hcover : E ⊆ marks ×ˢ S := by
    intro e he
    obtain ⟨ht, hs⟩ := Finset.mem_product.mp (hsub he)
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ht, hzero e he⟩, hs⟩
  have hn_bound := Finset.card_le_card hcover
  rw [Finset.card_product] at hn_bound
  have hbound : (E.card : ℝ) ≤ (marks.card : ℝ) * S.card := by exact_mod_cast hn_bound
  have hn' : (0 : ℝ) < S.card := by exact_mod_cast hn
  apply (le_of_mul_le_mul_right _ hn')
  simpa only [pow_two, mul_assoc] using hsize.trans hbound

/-- The geometric hypothesis supplied by dense group-table extraction and the
written cubic theorem. The records use the designated marks of the exact H1. -/
def CubicCaptureRecords : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S T : Finset ℝ², N ≤ S.card → T ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      τ * S.card ≤ T.card →
      (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * S.card ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 3 ∧
        ∃ E : Finset (ℝ² × ℝ²), E ⊆ T ×ˢ S ∧
          (∀ e ∈ E, eval (fun i => e.1 i) F = 0) ∧ c * (S.card : ℝ)^2 ≤ E.card

theorem registered_H1_of_cubic_capture (hcapture : CubicCaptureRecords) :
    OMA.R_Erdos101_erdos_101_R1.H1 := by
  intro τ hτ
  obtain ⟨c, hc, N, hN⟩ := hcapture τ hτ
  refine ⟨3, c, hc, max N 1, ?_⟩
  intro S T hn hTS hno hT hlines
  obtain ⟨F,hF,hd,E,hsub,hzero,hsize⟩ :=
    hN S T ((le_max_left N 1).trans hn) hTS hno hT hlines
  exact ⟨F,hF,hd,many_marked_zeros E F c (by omega) hsub hzero hsize⟩

#print axioms rectangle_completion
#print axioms many_records_on_one_curve
#print axioms many_marked_zeros
#print axioms registered_H1_of_cubic_capture
end
end Erdos101TableCapture
