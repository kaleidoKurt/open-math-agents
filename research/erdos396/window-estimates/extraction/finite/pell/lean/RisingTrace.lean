import PellOrbit

/-! The actual Pell trace excludes every dependent row to the right. -/

namespace Erdos396.PellSupply

private theorem u_two_steps (n : ℕ) : U (n+2) = U n*49 + 240*W n := by
  have h : U (n+2) = U n*U 2 + 24*W n*W 2 := Pell.xn_add _ _ _
  have hu : U 2 = 49 := by decide
  have hw : W 2 = 10 := by decide
  rw [h, hu, hw]
  ring

theorem u_mod_forty_eight (n : ℕ) : U n % 48 = 1 ∨ U n % 48 = 5 := by
  induction n using Nat.twoStepInduction with
  | zero => left; decide
  | one => right; decide
  | more n ih _ =>
    rw [u_two_steps]
    omega

theorem no_negative_unit_trace (n i : ℕ) :
    (96*(i:ℤ)+94) ≠ 98*(U n : ℤ) := by
  intro h
  have hnat : 96*i+94 = 98*U n := by exact_mod_cast h
  rcases u_mod_forty_eight n with h1 | h5 <;> omega

#print axioms Erdos396.PellSupply.u_mod_forty_eight
#print axioms Erdos396.PellSupply.no_negative_unit_trace

end Erdos396.PellSupply
