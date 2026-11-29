import Mathlib

/-! Coordinate identities in the two-point direction and cycle argument. -/

namespace TwoLiftPairs

variable {F : Type*} [Field F]

def gain (p q d : F) : F := (p - d) / (q - d)

theorem scalar_match (p q d u v : F) (h : q ≠ d) :
    u * (p - d) = v * (q - d) ↔ u * gain p q d = v := by
  rw [gain, ← mul_div_assoc, div_eq_iff (sub_ne_zero.mpr h)]

theorem distinct_weights (p q d u v : F) (hpq : p ≠ q) (hu : u ≠ 0)
    (h : u * (p - d) = v * (q - d)) : u ≠ v := by
  rintro rfl
  exact hpq (sub_left_inj.mp (mul_left_cancel₀ hu h))

theorem other_coordinate (x₁ x₂ x₀ y₁ y₂ y₀ u v : F) (hx : x₂ ≠ x₀)
    (hline : (y₁ - y₀) * (x₂ - x₀) = (y₂ - y₀) * (x₁ - x₀))
    (hmatch : u * (x₁ - x₀) = v * (x₂ - x₀)) :
    u * y₁ - v * y₂ = (u - v) * y₀ := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr hx)
  linear_combination u * hline + (y₂ - y₀) * hmatch

theorem cycle_to_pair (e b t a target : F) (hb : b ≠ 0) (ht : t ≠ 0)
    (h : e * b * t * a = target) : a * e = target / (t * b) := by
  apply (eq_div_iff (mul_ne_zero ht hb)).2
  linear_combination h

theorem menelaus_product (a b c : F) :
    Matrix.det (!![1, -a, 0; 0, 1, -b; -c, 0, 1] : Matrix (Fin 3) (Fin 3) F)
      = 1 - a * b * c := by
  simp [Matrix.det_fin_three]
  ring

theorem plane_neighbor (v h q : F) : v - (v - h * q) = h * q := by ring

end TwoLiftPairs

#print axioms TwoLiftPairs.scalar_match
#print axioms TwoLiftPairs.distinct_weights
#print axioms TwoLiftPairs.other_coordinate
#print axioms TwoLiftPairs.cycle_to_pair
#print axioms TwoLiftPairs.menelaus_product
#print axioms TwoLiftPairs.plane_neighbor
