import Mathlib

/-! Algebraic part of the centered cubic obstruction, using the tabulated group of 54b3. -/
namespace CubicFibers

theorem cayley_obstruction
    (points : ∀ X Y : ℚ, Y^2 = X^3 - 219*X + 1654 →
      X = -13 ∨ X = 3 ∨ X = 11 ∨ X = 35)
    (s t : ℚ) (curve : 54*(s*t)*(1-s^2)*(1-t^2) + (1-9*s^2)*(1-9*t^2) = 0) :
    s = 0 ∨ (s^2-1)*(9*s^2-1) = 0 := by
  let h := 6*s*t+1
  have rel : h^3 - 6*h^2 + 33*h - 24 - 36*h*(s-t)^2 = 0 := by
    dsimp [h]
    linear_combination 4*curve
  have hn : h ≠ 0 := by intro e; rw [e] at rel; norm_num at rel
  have ec : (-144*(s-t)/h)^2 = (11-24/h)^3 - 219*(11-24/h) + 1654 := by
    apply mul_right_cancel₀ (pow_ne_zero 3 hn)
    calc
      _ = 20736*h*(s-t)^2 := by field_simp; ring
      _ = 576*(h^3-6*h^2+33*h-24) := by linear_combination -576*rel
      _ = _ := by field_simp; ring
  have hvals : h=1 ∨ h=3 ∨ h= -1 := by
    rcases points _ _ ec with hx|hx|hx|hx <;> field_simp [hn] at hx
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exfalso
      linarith
    · exact Or.inr (Or.inr (by linarith))
  have elim (w : ℚ) (hw : s*t=w) :
      54*w*(1-s^2)*(s^2-w^2)+(1-9*s^2)*(s^2-9*w^2)=0 := by
    rw [← hw]
    linear_combination s^2*curve
  by_cases hs : s=0
  · exact Or.inl hs
  right
  dsimp [h] at hvals
  rcases hvals with hh|hh|hh
  · have he := elim 0 (by linarith)
    have hf : (1-9*s^2)*s^2=0 := by simpa using he
    have hz := (mul_eq_zero.mp hf).resolve_right (pow_ne_zero 2 hs)
    rw [show 9*s^2-1=0 by linarith only [hz], mul_zero]
  · have he := elim (1/3) (by linarith)
    linear_combination (-1/3:ℚ)*he
  · have he := elim (-1/3) (by linarith)
    linear_combination he

end CubicFibers
#print axioms CubicFibers.cayley_obstruction
