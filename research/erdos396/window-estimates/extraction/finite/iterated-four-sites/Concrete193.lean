import IteratedQuartic

namespace Erdos396.IteratedQuartic.Concrete193
noncomputable section
open Polynomial

/-- Rational parameter in the previously split outside rows. -/
def T : ℚ[X] := C (1/72502724)*(C 1177191677-C 193*X^2)

/-- The primitive integer coefficient vector, embedded in ℚ[X]. -/
def Q : ℚ[X] := C 37249*X^4+C 123592182*X^3-C 249356557384*X^2-
  C 1105557453055734*X-C 856293297149965113

theorem exact_factorization :
    (source (73/180) (-7093/180) 193).comp T =
    C ((1/12961590379940160:ℚ)^2)*(Q*Q.comp (-X)) := by
  apply Polynomial.funext
  intro x
  simp [source,T,Q]
  ring

theorem witness_data :
    let h := (553/73:ℚ)
    let y := (1796/219:ℚ)
    let z := (73/180)*h^2-7093/180+y
    y^2=((73/180)*h^2-7093/180)^2-193 ∧ z = -579/73 ∧
    ∀ v : ℚ, (((386/73^2)*v)^2-shift (73/180) (-7093/180) 193 h z) /
      scale h z 193=(1177191677-193*v^2)/72502724 := by
  norm_num [scale,shift]
  intro v
  ring

/-- An infinite progression maps into one of the previously certified
outside-factor progressions. The quotient on the left is integral. -/
theorem compatible_progression (k : ℤ) :
    ∃ t : ℤ, 72502724*(13211+51840*t) =
      1177191677-193*(862402519+3758541212160*k)^2 := by
  refine ⟨-38190736-386*862402519*k-193*72502724*51840*k^2,?_⟩
  ring

#print axioms exact_factorization
#print axioms witness_data
#print axioms compatible_progression
end
end Erdos396.IteratedQuartic.Concrete193
