import Mathlib

namespace GroupRectangleBasis

/-- The order of the three factors works in an arbitrary group. -/
theorem fourth_corner {G : Type*} [Group G] (a a' b b' : G) :
    (a' * b) * (a * b)⁻¹ * (a * b') = a' * b' := by group

/-- Three shared outputs force an equality of the two corner products. -/
theorem duplicate_rectangle {G : Type*} [Group G] (a a' b b' c c' d d' : G)
    (h₁ : a*b = c*d) (h₂ : a*b' = c*d') (h₃ : a'*b = c'*d) :
    a'*b' = c'*d' := by
  calc
    a'*b' = (a'*b)*(a*b)⁻¹*(a*b') := (fourth_corner a a' b b').symm
    _ = (c'*d)*(c*d)⁻¹*(c*d') := by rw [h₁, h₂, h₃]
    _ = c'*d' := fourth_corner c c' d d'

theorem shifted_integer_identity (i j s : ℤ) :
    (i+j+s) + (i-2*j-s) = 2*i-j := by ring

/-- Adjacent entries in one row determine the same oriented quotient. -/
theorem shared_quotient {G : Type*} [Group G] (a j k : G) :
    (a*j)⁻¹ * (a*k) = j⁻¹*k := by group

/-- A path giving the quotient equality recovers the missing entry. -/
theorem recover_partner {G : Type*} [Group G] (a j k s t : G)
    (h : a*j = s) (hq : j⁻¹*k = s⁻¹*t) : a*k = t := by
  calc
    a*k = (a*j)*(j⁻¹*k) := by group
    _ = s*(s⁻¹*t) := by rw [h, hq]
    _ = t := by group

end GroupRectangleBasis

#print axioms GroupRectangleBasis.fourth_corner
#print axioms GroupRectangleBasis.duplicate_rectangle
#print axioms GroupRectangleBasis.shifted_integer_identity
#print axioms GroupRectangleBasis.shared_quotient
#print axioms GroupRectangleBasis.recover_partner
