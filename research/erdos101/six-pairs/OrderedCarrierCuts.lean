import Mathlib

namespace OrderedCarrierCuts

def spin (x : Bool) : ℤ := if x then 1 else -1

/-- The four marked sides of a cut along an ordered segment have at most one switch. -/
theorem sign_identity (a b c d : Bool)
    (h : (if a = b then 0 else 1 : ℕ) + (if b = c then 0 else 1) +
      (if c = d then 0 else 1) ≤ 1) :
    spin a * spin b + spin c * spin b + spin c * spin d - spin a * spin d = 2 := by
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Capacity of the four unused pair tables when both alternating classes are bisected. -/
theorem shadow_capacity (lines a b c d error : ℝ)
    (h : 2 * lines ≤ (a*b-lines) + (c*b-lines) +
      (c*d-lines) + (a*d-lines) + error) :
    6 * lines ≤ (a+c)*(b+d) + error := by
  linarith only [h, mul_add (a+c) b d, add_mul a c b, add_mul a c d]

/-- The fixed signed sum forces a large absolute covariance on an original pair. -/
theorem one_pair_covariance (u v w z base error : ℝ)
    (h : u+v+w-z = 2-base) (hb : base ≤ error) :
    (2-error)/4 ≤ max (max |u| |v|) (max |w| |z|) := by
  set m := max (max |u| |v|) (max |w| |z|)
  have hu : u ≤ m := (le_abs_self _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hv : v ≤ m := (le_abs_self _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hw : w ≤ m := (le_abs_self _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hz : -z ≤ m := (neg_le_abs _).trans ((le_max_right _ _).trans (le_max_right _ _))
  linarith

end OrderedCarrierCuts

#print axioms OrderedCarrierCuts.sign_identity
#print axioms OrderedCarrierCuts.shadow_capacity
#print axioms OrderedCarrierCuts.one_pair_covariance
