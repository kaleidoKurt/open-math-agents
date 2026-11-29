import Mathlib

/-! Finite geometric identities used in the fourth-point and pin arguments. -/

namespace StraightLineLabels

/-- At an exterior mark all three available distance ratios satisfy one of
the displayed unit equations. The central gap has been normalized to one. -/
theorem exterior_equations (U V : ℝ) (hu : 1 < U) :
    1 / U + 1 / (U / (U-1)) = 1 ∧
    U * ((U+V-1)/U) + 1 = U+V ∧
    U * ((U+V-1)/(U-1)) + 1 = U+V+(U+V-1)/(U-1) := by
  have hu0 : U ≠ 0 := by linarith
  have hdiff : U-1 ≠ 0 := by linarith
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring

/-- A subsum of entries strictly above one can never be one.
This excludes every complementary vanishing subsum in the two longer equations. -/
theorem subsum_ne_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 < f i) : ∑ i ∈ s, f i ≠ 1 := by
  classical
  rcases s.eq_empty_or_nonempty with hs | ⟨j, hj⟩
  · simp [hs]
  · have hbound := Finset.single_le_sum (f := f)
        (fun i hi => (lt_trans zero_lt_one (hf i hi)).le) hj
    exact ne_of_gt (lt_of_lt_of_le (hf j hj) hbound)

/-- An affine fraction common to the lines gives three global additive labels. -/
theorem recover_labels {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p₁ p₂ p₃ : V) (u : ℝ) (h : p₃-p₁ = u • (p₃-p₂)) :
    p₁ + (u-1) • p₃ = u • p₂ := by
  rw [smul_sub] at h
  rw [sub_smul, one_smul]
  calc
    p₁ + (u • p₃ - p₃) = u • p₃ - (p₃-p₁) := by abel
    _ = u • p₃ - (u • p₃ - u • p₂) := congrArg (u • p₃ - ·) h
    _ = u • p₂ := by abel

/-- Scaling all physical points by a nonzero real preserves role injectivity. -/
theorem role_injective {V : Type*} [AddCommGroup V] [Module ℝ V]
    {u : ℝ} (hu : u ≠ 0) : Function.Injective (fun p : V => u • p) := by
  intro p q hpq
  simpa [smul_smul, hu] using congrArg (fun z : V => u⁻¹ • z) hpq

/-- All three signed distance products give the square of each individual
distance in the same multiplicative coset. -/
theorem three_products {G : Type*} [CommGroup G] (H : Subgroup G)
    (a b c s : G) (hab : a*b/s ∈ H) (hac : a*c/s ∈ H)
    (hbc : b*c/s ∈ H) : a^2/s ∈ H := by
  convert H.div_mem (H.mul_mem hab hac) hbc using 1
  apply Additive.ofMul.injective
  simp only [ofMul_div, ofMul_mul, ofMul_pow]
  abel

/-- The influence of a choice of affine chart on one marked spoke is a
nonconstant fractional linear change as long as its determinant is nonzero. -/
theorem fractional_injective {F : Type*} [Field F] (a b c d s t : F)
    (hdet : a*d-b*c ≠ 0) (hs : c*s+d ≠ 0) (ht : c*t+d ≠ 0)
    (h : (a*s+b)/(c*s+d) = (a*t+b)/(c*t+d)) : s = t := by
  have eq := (div_eq_div_iff hs ht).1 h
  have hz : (a*d-b*c)*(s-t) = 0 := by linear_combination eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hdet)

/-- Three concurrent rays in a coordinate triangle provide honest products. -/
theorem concurrent_products {F : Type*} [Field F] (x y z : F) (hz : z ≠ 0) :
    (y/z)*(z/x)=y/x := by
  by_cases hx : x = 0
  · simp [hx]
  · field_simp

end StraightLineLabels

#print axioms StraightLineLabels.exterior_equations
#print axioms StraightLineLabels.subsum_ne_one
#print axioms StraightLineLabels.recover_labels
#print axioms StraightLineLabels.role_injective
#print axioms StraightLineLabels.three_products
#print axioms StraightLineLabels.fractional_injective
#print axioms StraightLineLabels.concurrent_products
