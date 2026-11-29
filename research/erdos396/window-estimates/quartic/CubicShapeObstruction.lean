import Mathlib

/-! The discriminant obstruction for split fibers at levels 0, D and 2D.
The finite rational-point list is the explicit elliptic input. -/

namespace CubicShapes

theorem split_discriminant (x y : ℚ) :
    ((x-y)*(2*x+y)*(x+2*y))^2 =
      4*(x^2+x*y+y^2)^3 - 27*(x*y*(x+y))^2 := by ring

theorem three_square_obstruction
    (points : ∀ X Y : ℚ, Y^2 = X^3 - 39*X - 70 → Y = 0)
    (r s t : ℚ) (h1 : r^2-s^2 = 3) (h2 : r^2-t^2 = 12) : False := by
  have e1 : s^2 = r^2-3 := by linarith
  have e2 : t^2 = r^2-12 := by linarith
  have curve : (r*s*t)^2 = (r^2-5)^3 - 39*(r^2-5) - 70 := by
    rw [mul_pow, mul_pow, e1, e2]
    ring
  rcases mul_eq_zero.mp (points _ _ curve) with h | ht
  · rcases mul_eq_zero.mp h with hr | hs
    · rw [hr] at h1
      nlinarith [sq_nonneg s]
    · rw [hs] at h1
      nlinarith [sq_nonneg t]
  · have hns : ¬ IsSquare (12 : ℚ) := by norm_num
    exact hns ⟨r, by rw [ht] at h2; nlinarith⟩

theorem no_inflection_triple
    (points : ∀ X Y : ℚ, Y^2 = X^3 - 39*X - 70 → Y = 0)
    (A D r s t : ℚ) (hD : D ≠ 0)
    (h0 : r^2 = 4*A^3) (h1 : s^2 = 4*A^3 - 27*D^2)
    (h2 : t^2 = 4*A^3 - 27*(2*D)^2) : False := by
  apply three_square_obstruction points (r/(3*D)) (s/(3*D)) (t/(3*D))
  · field_simp
    nlinarith only [h0, h1]
  · field_simp
    nlinarith only [h0, h2]

theorem no_critical_endpoint
    (points : ∀ X Y : ℚ, Y^2 = X^3-4*X → Y = 0)
    (H s t u : ℚ) (hs : H-1=3*s^2) (ht : 2*(H-2)=3*t^2)
    (hu : H-3=u^2) : False := by
  have curve : (6*s*t*u)^2=(2*(H-2))^3-4*(2*(H-2)) := by
    calc
      _ = 8*(3*s^2)*(3*t^2/2)*(u^2) := by ring
      _ = 8*(H-1)*(H-2)*(H-3) := by
        rw [←hs, ←hu, show 3*t^2/2=H-2 by linarith]
      _ = _ := by ring
  rcases mul_eq_zero.mp (points _ _ curve) with hst | hzero
  · rcases mul_eq_zero.mp hst with hs0 | ht0
    · have sn : s=0 := by rcases mul_eq_zero.mp hs0 with h6 | hh; norm_num at h6; exact hh
      rw [sn] at hs
      nlinarith [sq_nonneg u]
    · rw [ht0] at ht
      nlinarith [sq_nonneg u]
  · rw [hzero] at hu
    have hns : ¬IsSquare (6:ℚ) := by norm_num
    exact hns ⟨3*s, by nlinarith only [hu, hs]⟩

theorem cubic_at_root (A B c m p k : ℚ) (h : c^3-A*c=B) (hm : m=c+p*k) :
    m^3-A*m-B = (3*c^2-A)*p*k + 3*c*(p*k)^2 + (p*k)^3 := by
  rw [hm, ←h]
  ring

end CubicShapes

#print axioms CubicShapes.split_discriminant
#print axioms CubicShapes.no_inflection_triple
#print axioms CubicShapes.no_critical_endpoint
#print axioms CubicShapes.cubic_at_root
