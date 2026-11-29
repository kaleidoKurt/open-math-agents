import Mathlib

/-! Algebra used to test an unordered pair on a marked spoke. -/

namespace RadialPairs

variable {F : Type*} [Field F]

theorem pair_identity (a b c u v : F) (h : c*u*v - a*(u+v) - b = 0) :
    (c*u-a)*(c*v-a) = a^2 + b*c := by
  linear_combination c * h

theorem regular_denominator (a b c u v : F) (h : c*u*v - a*(u+v) - b = 0)
    (hn : a^2 + b*c ≠ 0) : c*u-a ≠ 0 := by
  intro hz
  apply hn
  rw [← pair_identity a b c u v h, hz, zero_mul]

theorem exchange (a b c u v : F) (h : c*u*v - a*(u+v) - b = 0)
    (hn : a^2 + b*c ≠ 0) :
    (a*u+b)/(c*u-a) = v ∧ (a*v+b)/(c*v-a) = u := by
  have h' : c*v*u - a*(v+u) - b = 0 := by linear_combination h
  constructor
  · apply (div_eq_iff (regular_denominator a b c u v h hn)).2
    linear_combination -h
  · apply (div_eq_iff (regular_denominator a b c v u h' hn)).2
    linear_combination -h

theorem singular_pair (a b c u v : F) (h : c*u*v - a*(u+v) - b = 0)
    (hz : a^2 + b*c = 0) (hc : c ≠ 0) : u = a/c ∨ v = a/c := by
  have prod := (pair_identity a b c u v h).trans hz
  rcases mul_eq_zero.mp prod with h₁ | h₂
  · left
    apply (eq_div_iff hc).2
    simpa [mul_comm] using sub_eq_zero.mp h₁
  · right
    apply (eq_div_iff hc).2
    simpa [mul_comm] using sub_eq_zero.mp h₂

/-- The threshold for classes of curves can be charged against the number
of physical source-target pairs even if the classes have unequal sizes. -/
theorem class_charge (a b k : ℕ) (hk : k ≤ max a b) :
    k * min a b ≤ a*b := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab] at hk
    rw [min_eq_left hab, mul_comm k a]
    exact Nat.mul_le_mul_left a hk
  · rw [max_eq_left hba] at hk
    rw [min_eq_right hba]
    exact Nat.mul_le_mul_right b hk

end RadialPairs

#print axioms RadialPairs.pair_identity
#print axioms RadialPairs.regular_denominator
#print axioms RadialPairs.exchange
#print axioms RadialPairs.singular_pair
#print axioms RadialPairs.class_charge
