import Mathlib

/-! The residual quadratic for a line meeting a real monic quartic graph.
It gives the concrete discriminant used in the moving-secant argument. -/
namespace QuarticSecant

def graph (a b c e t : ℝ) := t^4 + a*t^3 + b*t^2 + c*t + e

def residual (a b z p r : ℝ) :=
  r^2+(z+p+a)*r+(z^2+z*p+p^2+a*(z+p)+b)

def discriminant (a b z p : ℝ) :=
  -3*z^2-2*z*p-3*p^2-2*a*(z+p)+a^2-4*b

theorem chord_factor (a b c e z p r : ℝ) :
    (p-z)*(graph a b c e r-graph a b c e z)-(r-z)*(graph a b c e p-graph a b c e z) =
      (p-z)*(r-z)*(r-p)*residual a b z p r := by unfold graph residual; ring

theorem square_of_third_point {a b c e z p r : ℝ} (hp : p ≠ z) (hz : r ≠ z) (hr : r ≠ p)
    (col : (p-z)*(graph a b c e r-graph a b c e z)=(r-z)*(graph a b c e p-graph a b c e z)) :
    (2*r+z+p+a)^2=discriminant a b z p := by
  have h := chord_factor a b c e z p r
  rw [col,sub_self] at h
  have h' : residual a b z p r = 0 := (mul_eq_zero.mp h.symm).resolve_left
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hp) (sub_ne_zero.mpr hz)) (sub_ne_zero.mpr hr))
  unfold discriminant
  unfold residual at h'
  linear_combination 4*h'

/-- The homogeneous quadratic part of the discriminant has nonzero determinant. -/
theorem nondegenerate_quadratic_part : ((-3:ℝ)*(-3)-(-1)^2) = 8 := by norm_num

#print axioms square_of_third_point
end QuarticSecant
