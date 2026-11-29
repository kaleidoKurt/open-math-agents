import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2
import Mathlib

/-! Projection of an affine line in homogeneous coordinates, and the
unconditional four-point bound used on each progression fiber. -/
namespace Erdos101ProjectiveLift

open EuclideanGeometry
open scoped Classical
noncomputable section

/-- Affine coordinates with the homogeneous coordinate first. -/
def lift (s : ℝ) (p : ℝ²) : ℝ × ℝ² := (s, s • p)

theorem project_fiber {a b c : ℝ} {p q r : ℝ²} (hc : c ≠ 0)
    (h : lift c r ∈ line[ℝ, lift a p, lift b q]) : r ∈ line[ℝ, p, q] := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  have hmass := congrArg Prod.fst ht
  simp [AffineMap.lineMap_apply_module', lift] at hmass
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨t*b/c, ?_⟩
  ext i
  have hcoord := congrArg (fun v : ℝ × ℝ² => v.2 i) ht
  simp [AffineMap.lineMap_apply_module', lift] at hcoord ⊢
  field_simp
  linear_combination hcoord - (p i) * hmass

/-- Any list of physical points whose nonzero representatives lie on one
affine line through the indicated lifts occupies at most four points. -/
theorem fiber_card_le_four {S U : Finset ℝ²} (hcap : NonCollinearFor 5 (S : Set ℝ²))
    (hUS : U ⊆ S) (p q : ℝ²) (a b : ℝ)
    (hf : ∀ r ∈ U, ∃ c : ℝ, c ≠ 0 ∧ lift c r ∈ line[ℝ, lift a p, lift b q]) :
    U.card ≤ 4 := by
  classical
  have sub : U ⊆ S.filter (fun r => r ∈ line[ℝ, p, q]) := by
    intro r hr
    obtain ⟨c,hc,h⟩ := hf r hr
    exact Finset.mem_filter.mpr ⟨hUS hr, project_fiber hc h⟩
  exact (Finset.card_le_card sub).trans
    (OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2.line_card_le_four hcap p q)

/-- A division ratio in affine coordinates supplies three additive lifts. -/
theorem ratio_gives_sum (p q : ℝ²) (t : ℝ) :
    lift (1-t) p + lift t q = lift 1 (AffineMap.lineMap p q t) := by
  apply Prod.ext
  · simp [lift]
  · simp [lift, AffineMap.lineMap_apply_module]

#print axioms project_fiber
#print axioms fiber_card_le_four
#print axioms ratio_gives_sum
end
end Erdos101ProjectiveLift
