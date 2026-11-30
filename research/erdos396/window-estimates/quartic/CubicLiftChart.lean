import FormalConjectures.ErdosProblems.«727»

/-! Quadratic substitutions that factor four consecutive factorial-window positions. -/

namespace CubicLiftChart

/-- A quadratic fiber splits into two quadratic factors after a quadratic
substitution if the two conjugate values lift to conjugate squares. -/
theorem quadratic_lift (x c k h d u v : ℚ)
    (hh : k + c*h = u^2 + d*v^2) (hc : c = 2*u*v) :
    (x^2 - (k + c*h))^2 - c^2*d =
      ((x-u)^2-d*v^2)*((x+u)^2-d*v^2) := by
  rw [hh, hc]
  ring

/-- This choice works simultaneously for the residual quadratics at any two
rational roots r and s with nonzero sum. Their discriminants may differ. -/
theorem two_centers (A r s x : ℚ) :
    let L := r+s
    let K := 9*L^2+16*A+12*r*s
    let C := 24*L
    ∀ v ∈ ({r,s} : Finset ℚ),
      (x^2-(K-C*v/2))^2-C^2*(A-3*v^2/4) =
       ((x-3*L)^2-(16*A-12*v^2))*((x+3*L)^2-(16*A-12*v^2)) := by
  dsimp
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl <;> ring

def numerator (x : ℤ) : ℤ :=
  (x^2-3961)^3 - 61*240^2*(x^2-3961) - 180*240^3

abbrev H : ℤ := 1658880000

theorem integral {x : ℤ} (hx : x ≡ 682707869 [ZMOD H]) : H ∣ numerator x := by
  have h := (hx.pow 2).sub_right 3961
  have hg : numerator x ≡ numerator 682707869 [ZMOD H] :=
    ((h.pow 3).sub (h.mul_left (61*240^2))).sub_right (180*240^3)
  apply Int.modEq_zero_iff_dvd.mp
  exact hg.trans (by decide +kernel)

theorem four_rows (x : ℤ) :
    numerator x = (x^2-6121)*(x^2-3001)*(x^2-2761) ∧
    numerator x + H = (x-61)*(x+61)*(x^2-30*x-3631)*(x^2+30*x-3631) ∧
    numerator x + 2*H = (x^2-4201)*(x^2-120*x+3359)*(x^2+120*x+3359) ∧
    numerator x + 3*H = (x^2-5161)*(x^2-4921)*(x^2-1801) := by
  dsimp [numerator,H]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

end CubicLiftChart

#print axioms CubicLiftChart.quadratic_lift
#print axioms CubicLiftChart.two_centers
#print axioms CubicLiftChart.integral
#print axioms CubicLiftChart.four_rows
