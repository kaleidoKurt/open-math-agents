import Mathlib

/-! Algebraic steps for the fourth-point cross-ratio and residue arguments. -/

namespace FourthRatio

/-- The coefficients on opposite edges of the four labels agree. -/
theorem expand_ratio (a b c d k : ℝ) :
    (a-c)*(b-d) - k*(a-d)*(b-c) =
      (1-k)*(a*b+c*d) + k*(a*c+b*d) - (a*d+b*c) := by
  ring

/-- A binomial difference has least and greatest exponent summing to the
    sum of the two input exponents. This makes the cross-ratio weight zero. -/
theorem ratio_weight_zero (i j k l h : ℤ)
    (low : min i k + min j l = h + min i l + min j k)
    (high : max i k + max j l = h + max i l + max j k) : h = 0 := by
  have pair (x y : ℤ) : min x y + max x y = x+y := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, add_comm]
  linarith [pair i k, pair j l, pair i l, pair j k]

private def slice (i j k l v : ℤ) (a b c d A B C : ℝ) : ℝ :=
  (if i+j = v then A*a*b else 0) + (if i+k = v then B*a*c else 0) +
  (if i+l = v then C*a*d else 0) + (if j+k = v then C*b*c else 0) +
  (if j+l = v then B*b*d else 0) + (if k+l = v then A*c*d else 0)

private theorem singleton_impossible (a b c d A B C : ℝ)
    (hd : d ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hC : C ≠ 0)
    (hs : A+B+C = 0)
    (hc : A*a*b+B*a*c+C*b*c = 0)
    (hl : d*(C*a+B*b+A*c) = 0) : False := by
  have hn := (mul_eq_zero.mp hl).resolve_left hd
  have h : C*(a-b)*(a-c) = 0 := by
    linear_combination hc + a * hn - a * (b+c) * hs
  exact (mul_ne_zero (mul_ne_zero hC (sub_ne_zero.mpr hab)) (sub_ne_zero.mpr hac)) h

/-- If every coefficient at every integer weight vanishes, a nonconstant
    ordered weight must put opposite real coordinates in the two middle places.
    We specify the slices explicitly so the statement has no polynomial imports
    beyond basic ring arithmetic. -/
theorem ordered_weights (i j k l : ℤ) (a b c d A B C : ℝ)
    (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) (hil : i < l)
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hdb : d ≠ b) (hdc : d ≠ c)
    (hA : A ≠ 0) (hC : C ≠ 0) (hs : A+B+C = 0)
    (h : ∀ v : ℤ,
      (if i+j = v then A*a*b else 0) + (if i+k = v then B*a*c else 0) +
      (if i+l = v then C*a*d else 0) + (if j+k = v then C*b*c else 0) +
      (if j+l = v then B*b*d else 0) + (if k+l = v then A*c*d else 0) = 0) :
    j = k ∧ b+c = 0 := by
  have h' : ∀ v, slice i j k l v a b c d A B C = 0 := h
  have heq : j = k := by
    by_contra hne
    have hm := h' (i+j)
    simp (disch := omega) only [slice, if_neg, if_true, add_zero] at hm
    exact (mul_ne_zero (mul_ne_zero hA ha) hb) hm
  subst k
  refine ⟨rfl, ?_⟩
  by_cases hleft : i = j
  · subst i
    have h0 := h' (j+j)
    have h1 := h' (j+l)
    simp (disch := omega) only [slice, if_neg, if_true, add_zero, zero_add] at h0 h1
    exact (singleton_impossible a b c d A B C hd hab hac hC hs h0
      (by linear_combination h1)).elim
  by_cases hright : j = l
  · subst l
    have h0 := h' (j+j)
    have h1 := h' (i+j)
    simp (disch := omega) only [slice, if_neg, if_true, add_zero, zero_add] at h0 h1
    exact (singleton_impossible d c b a A B C ha hdc hdb hC hs
      (by linear_combination h0) (by linear_combination h1)).elim
  have hm := h' (i+j)
  have hM := h' (j+l)
  simp (disch := omega) only [slice, if_neg, if_true, add_zero, zero_add] at hm hM
  have small : a*(A*b+B*c) = 0 := by linear_combination hm
  have large : d*(B*b+A*c) = 0 := by linear_combination hM
  have sm := (mul_eq_zero.mp small).resolve_left ha
  have lg := (mul_eq_zero.mp large).resolve_left hd
  have hz : (A+B)*(b+c) = 0 := by linear_combination sm + lg
  exact (mul_eq_zero.mp hz).resolve_left (by intro he; apply hC; linarith)

/-- This Pluecker quotient is the cross-ratio of the four parameters
    -t, t, -1, 1 in one of their orderings. -/
theorem shell_ratio (t : ℤ) : (t+1)^2 - (t-1)^2 = 4*t := by ring

/-- If the outer parameter reduces to zero, both cross-ratio products
    reduce to the same unit in any residue field. -/
theorem shell_reduction {K : Type*} [Field K] (t : K) (h : t = 0) :
    (t+1)^2 = 1 ∧ (t-1)^2 = 1 ∧ 4*t = 0 := by simp [h]

end FourthRatio

#print axioms FourthRatio.expand_ratio
#print axioms FourthRatio.ratio_weight_zero
#print axioms FourthRatio.ordered_weights
#print axioms FourthRatio.shell_ratio
#print axioms FourthRatio.shell_reduction
