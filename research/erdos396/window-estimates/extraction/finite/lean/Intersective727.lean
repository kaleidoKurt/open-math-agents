import Intersective
import PolynomialExamples

/-! The scaled Borevich–Shafarevich example has an even representative at every
positive modulus. Applying the existing integer-polynomial criterion gives a
root-free polynomial specialization of the exact catalogue proposition. -/
namespace Erdos396.Intersective
open Polynomial Erdos396.CongruenceSupply Erdos396.Progression

noncomputable def scaledPolynomial : Polynomial ℤ :=
  (X^2-52)*(X^2-68)*(X^2-884)

theorem scaled_value (x : ℤ) : scaledPolynomial.eval x =
    (x^2-52)*(x^2-68)*(x^2-884) := by simp [scaledPolynomial]

theorem scaled_no_rational_root (x : ℚ) : (x^2-52)*(x^2-68)*(x^2-884) ≠ 0 := by
  rw [show (x^2-52)*(x^2-68)*(x^2-884)=64*F (x/2) by unfold F; ring]
  exact mul_ne_zero (by norm_num) (no_rational_root _)

theorem scaled_twice (r : ℕ) : scaledPolynomial.eval ((2*r:ℕ):ℤ)=64*F (r:ℤ) := by
  rw [scaled_value]; unfold F; push_cast; ring

theorem scaled_even_root (q : ℕ) (hq : 0<q) :
    ∃ r : ℕ, q ∣ (scaledPolynomial.eval ((2*r:ℕ):ℤ)).natAbs := by
  obtain ⟨r,hr⟩ := every_modulus q hq
  refine ⟨r,Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr ?_)⟩
  rw [scaled_twice]
  exact dvd_mul_of_dvd_right hr 64

theorem erdos727_iff_intersective_sextic :
    (type_of% @Erdos727.erdos_727) ↔ ∀ M q : ℕ, 0<q → ∃ n : ℕ, Descending M n ∧
      q ∣ (scaledPolynomial.eval ((2*n:ℕ):ℤ)).natAbs := by
  apply integer_polynomial_criterion scaledPolynomial _ scaled_even_root
  intro h he
  rw [scaled_value] at he
  exact scaled_no_rational_root ((2*h+1:ℕ):ℚ) (by exact_mod_cast he)

/-- The constant scale cancels under the universal modulus quantifier, yielding
the original three unscaled quadratic factors directly at the endpoint. -/
theorem erdos727_iff_original_sextic :
    (type_of% @Erdos727.erdos_727) ↔ ∀ M q : ℕ, 0<q → ∃ n : ℕ, Descending M n ∧
      (q:ℤ) ∣ (((n:ℤ)^2-13)*((n:ℤ)^2-17)*((n:ℤ)^2-221)) := by
  rw [erdos727_iff_intersective_sextic]
  constructor
  · intro h M q hq
    obtain ⟨n,hn,hd⟩ := h M (64*q) (by omega)
    refine ⟨n,hn,?_⟩
    have hh := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)
    rw [Nat.cast_mul,Nat.cast_ofNat,scaled_twice] at hh
    exact (mul_dvd_mul_iff_left (by norm_num : (64:ℤ)≠0)).mp hh
  · intro h M q hq
    obtain ⟨n,hn,hd⟩ := h M q hq
    refine ⟨n,hn,Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr ?_)⟩
    rw [scaled_twice]
    exact dvd_mul_of_dvd_right hd 64

end Erdos396.Intersective
#print axioms Erdos396.Intersective.scaled_no_rational_root
#print axioms Erdos396.Intersective.scaled_even_root
#print axioms Erdos396.Intersective.erdos727_iff_intersective_sextic

#print axioms Erdos396.Intersective.erdos727_iff_original_sextic
