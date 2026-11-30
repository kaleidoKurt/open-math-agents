import Mathlib

namespace MatrixLabelSlopes

/-- Eliminate the common output derivative while preserving matrix order. -/
theorem cancel_outer_units {R : Type*} [Ring R] [Algebra ℝ R]
    (a b : Rˣ) (da db dc : R) (α β : ℝ)
    (ha : da * (b : R) = α • dc) (hb : (a : R) * db = β • dc) :
    β • ((↑a⁻¹ : R) * da) = α • (db * (↑b⁻¹ : R)) := by
  have cross : β • (da * (b : R)) = α • ((a : R) * db) := by
    rw [ha, hb, smul_comm]
  calc
    β • ((↑a⁻¹ : R) * da) =
        ((↑a⁻¹ : R) * (β • (da * (b : R)))) * (↑b⁻¹ : R) := by
      simp [mul_assoc]
    _ = ((↑a⁻¹ : R) * (α • ((a : R) * db))) * (↑b⁻¹ : R) := by rw [cross]
    _ = α • (db * (↑b⁻¹ : R)) := by
      simp [← mul_assoc]

/-- Signed brackets of the output direction eliminate its two coefficients. -/
theorem slope_bracket_cancel {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p₁ p₂ q₁ q₂ d₁ d₂ α β : ℝ) (x y : V)
    (h₁ : d₁ = α*p₁+β*q₁) (h₂ : d₂ = α*p₂+β*q₂) (hs : β • x = α • y) :
    (p₁*d₂-p₂*d₁) • x + (q₁*d₂-q₂*d₁) • y = 0 := by
  have hp : p₁*d₂-p₂*d₁ = (p₁*q₂-p₂*q₁)*β := by rw [h₁,h₂]; ring
  have hq : q₁*d₂-q₂*d₁ = -((p₁*q₂-p₂*q₁)*α) := by rw [h₁,h₂]; ring
  rw [hp, hq, neg_smul, mul_smul, mul_smul, hs, add_neg_cancel]

end MatrixLabelSlopes

#print axioms MatrixLabelSlopes.cancel_outer_units
#print axioms MatrixLabelSlopes.slope_bracket_cancel
