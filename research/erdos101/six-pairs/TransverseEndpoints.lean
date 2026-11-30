import Mathlib

namespace TransverseEndpoints

/-- The change in interpolation at a fixed pencil center is second order
in the endpoint normal and horizontal displacements. -/
theorem chord_error (s t b u v w : ℝ)
    (h : (1 + t - s) * w = (1 + t - b) * u + (b - s) * v) :
    (1 + t - s) * (w - ((1 - b) * u + b * v)) =
      (b * (s - t) - s) * (v - u) := by
  linear_combination h

/-- For a named native record, a vanishing interpolation error gives an
exact identity on the limiting scalar labels. -/
theorem limit_record (w l u v : ℕ → ℝ) (W L U V : ℝ)
    (hw : Filter.Tendsto w Filter.atTop (nhds W))
    (hl : Filter.Tendsto l Filter.atTop (nhds L))
    (hu : Filter.Tendsto u Filter.atTop (nhds U))
    (hv : Filter.Tendsto v Filter.atTop (nhds V))
    (he : Filter.Tendsto (fun n => w n - ((1 - l n) * u n + l n * v n))
      Filter.atTop (nhds 0)) : W = (1 - L) * U + L * V := by
  have h₁ : Filter.Tendsto (fun n => (1 : ℝ) - l n) Filter.atTop (nhds (1 - L)) :=
    tendsto_const_nhds.sub hl
  have h₂ := hw.sub ((h₁.mul hu).add (hl.mul hv))
  exact sub_eq_zero.mp (tendsto_nhds_unique h₂ he)

/-- A limit record with two distinct endpoint positions gives an affine
map, with the same coefficients for every occurrence of the center. -/
theorem affine_record (W L U V : ℝ) (hL : L ≠ 0)
    (h : W = (1 - L) * U + L * V) :
    V = ((L - 1) / L) * U + W / L := by
  field_simp
  linarith only [h]

end TransverseEndpoints

#print axioms TransverseEndpoints.chord_error
#print axioms TransverseEndpoints.limit_record
#print axioms TransverseEndpoints.affine_record
