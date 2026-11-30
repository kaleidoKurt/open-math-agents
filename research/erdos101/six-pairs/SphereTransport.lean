import Mathlib

namespace SphereTransport

/-- A Gram error with three distinct affine zeros has all coefficients zero. -/
theorem quadratic_three_zeros {F : Type*} [Field F] (a b c x y z : F)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hx : a + b*x + c*x^2 = 0) (hy : a + b*y + c*y^2 = 0)
    (hz : a + b*z + c*z^2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have secant (r s : F) (hrs : r ≠ s)
      (hr : a + b*r + c*r^2 = 0) (hs : a + b*s + c*s^2 = 0) :
      b + c*(r+s) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hrs)
    linear_combination hr - hs
  have h₁ := secant x y hxy hx hy
  have h₂ := secant y z hyz hy hz
  have hc : c = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr hxz)
    linear_combination h₁ - h₂
  simp [hc] at h₁
  exact ⟨by simpa [hc, h₁] using hx, h₁, hc⟩

/-- Integral values on a determinant-one basis recover integral frame entries. -/
theorem unimodular_integrality (a b c d y z : ℤ) (u v : ℚ)
    (hdet : a*d-b*c = 1) (hy : (a:ℚ)*u+b*v = y) (hz : (c:ℚ)*u+d*v = z) :
    ∃ i j : ℤ, u = i ∧ v = j := by
  have h : (a:ℚ)*d-b*c = 1 := by exact_mod_cast hdet
  refine ⟨d*y-b*z, a*z-c*y, ?_, ?_⟩
  · calc
      u = ((a:ℚ)*d-b*c)*u := by rw [h, one_mul]
      _ = ((d*y-b*z : ℤ) : ℚ) := by
        push_cast
        linear_combination (d:ℚ)*hy - (b:ℚ)*hz
  · calc
      v = ((a:ℚ)*d-b*c)*v := by rw [h, one_mul]
      _ = ((a*z-c*y : ℤ) : ℚ) := by
        push_cast
        linear_combination (a:ℚ)*hz - (c:ℚ)*hy

/-- The four-term label law holds after every linear word evaluation. -/
theorem four_word (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ u v : ℤ)
    (ha : 5*a₀+a₃ = 2*a₁+4*a₂) (hb : 5*b₀+b₃ = 2*b₁+4*b₂) :
    5*(a₀*u+b₀*v)+(a₃*u+b₃*v) =
      2*(a₁*u+b₁*v)+4*(a₂*u+b₂*v) := by
  linear_combination u*ha + v*hb

open scoped RealInnerProductSpace

/-- Positive definiteness transfers the third vector's two-coordinate relation. -/
theorem transfer_third {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v w : E) (a b : ℝ)
    (hu : ⟪w,u⟫ = a*⟪u,u⟫ + b*⟪v,u⟫)
    (hv : ⟪w,v⟫ = a*⟪u,v⟫ + b*⟪v,v⟫)
    (hw : ⟪w,w⟫ = a*⟪w,u⟫ + b*⟪w,v⟫) : w = a • u + b • v := by
  let d := w - (a • u + b • v)
  have du : ⟪d,u⟫ = 0 := by
    simpa only [d, inner_sub_left, inner_add_left, real_inner_smul_left, sub_eq_zero] using hu
  have dv : ⟪d,v⟫ = 0 := by
    simpa only [d, inner_sub_left, inner_add_left, real_inner_smul_left, sub_eq_zero] using hv
  have dw : ⟪d,w⟫ = 0 := by
    simpa only [d, inner_sub_left, inner_add_left, real_inner_smul_left, sub_eq_zero,
      real_inner_comm w u, real_inner_comm w v] using hw
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  change ⟪d,w - (a • u + b • v)⟫ = 0
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right, du, dv, dw]
  ring

/-- Reversing a strictly positive Gram product is incompatible with positivity. -/
theorem flipped_gram_negative (a b c : ℝ) (hprod : 0 < a*b*c)
    (hflat : 1-a^2-b^2-c^2+2*a*b*c = 0) :
    1-a^2-b^2-c^2-2*a*b*c < 0 := by
  nlinarith only [hprod, hflat]

end SphereTransport

#print axioms SphereTransport.quadratic_three_zeros
#print axioms SphereTransport.unimodular_integrality
#print axioms SphereTransport.four_word
#print axioms SphereTransport.transfer_third
#print axioms SphereTransport.flipped_gram_negative
