import Mathlib

/-! # A finite certificate for the mass of a common zero event

The unnormalized finite matrix formula also applies to the actual arithmetic
counts before their limiting Gram matrix is diagonal. -/

namespace Erdos396.FiniteKernel
open Finset
open scoped BigOperators

theorem energy {X I : Type*} (s : Finset X) (u : Finset I)
    (w : X → ℝ) (c : I → ℝ) (f : I → X → ℝ) :
    ∑ x ∈ s, w x * (∑ i ∈ u, c i * f i x)^2 =
      ∑ i ∈ u, ∑ j ∈ u, (c i * c j) * ∑ x ∈ s, w x * f i x * f j x := by
  classical
  calc
    _ = ∑ x ∈ s, ∑ i ∈ u, ∑ j ∈ u, c i*c j*(w x*f i x*f j x) := by
      apply sum_congr rfl
      intro x _
      rw [pow_two, sum_mul, mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [mul_sum]

theorem event_gram_bound {X I : Type*} (s a : Finset X) (u : Finset I)
    (ha : a ⊆ s) (w : X → ℝ) (hw : ∀ x ∈ s, 0 ≤ w x)
    (c v : I → ℝ) (f : I → X → ℝ) (hf : ∀ x ∈ a, ∀ i ∈ u, f i x = v i) :
    (∑ x ∈ a, w x) * (∑ i ∈ u, c i*v i)^2 ≤
      ∑ i ∈ u, ∑ j ∈ u, (c i*c j) * ∑ x ∈ s, w x*f i x*f j x := by
  rw [← energy, sum_mul]
  calc
    _ = ∑ x ∈ a, w x * (∑ i ∈ u, c i*f i x)^2 := by
      apply sum_congr rfl
      intro x hx
      apply congrArg (fun z : ℝ => w x*z^2)
      apply sum_congr rfl
      intro i hi
      rw [hf x hx i hi]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg ha fun x hx _ => mul_nonneg (hw x hx) (sq_nonneg _)

theorem orthonormal_zero_mass {X I : Type*} [DecidableEq I]
    (s a : Finset X) (u : Finset I) (ha : a ⊆ s)
    (w : X → ℝ) (hw : ∀ x ∈ s, 0 ≤ w x)
    (v : I → ℝ) (f : I → X → ℝ) (hf : ∀ x ∈ a, ∀ i ∈ u, f i x = v i)
    (hg : ∀ i ∈ u, ∀ j ∈ u, ∑ x ∈ s, w x*f i x*f j x = if i=j then 1 else 0)
    (hK : 0 < ∑ i ∈ u, v i^2) :
    ∑ x ∈ a, w x ≤ 1/(∑ i ∈ u, v i^2) := by
  have he := event_gram_bound s a u ha w hw v v f hf
  have gram : (∑ i ∈ u, ∑ j ∈ u, v i*v j*(∑ x ∈ s, w x*f i x*f j x)) =
      ∑ i ∈ u, v i^2 := by
    apply sum_congr rfl
    intro i hi
    calc
      _ = ∑ j ∈ u, (if j=i then v i^2 else 0) := by
        apply sum_congr rfl
        intro j hj
        rw [hg i hi j hj]
        split_ifs with h h' <;> grind [sq]
      _ = _ := by simp [hi]
  rw [gram] at he
  simp only [← sq] at he
  rw [le_div_iff₀ hK]
  apply (mul_le_mul_iff_left₀ hK).mp
  nlinarith [he]

/-- The extra odd moment gives a lower certificate on nonnegative integer-valued observations. -/
theorem integer_zero_sandwich {X : Type*} (s : Finset X) (w : X → ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x) (z : X → ℕ) (f : X → ℝ) (K J : ℝ) (hK : 0 < K)
    (hzero : ∀ x ∈ s, z x = 0 → f x = K)
    (hnorm : ∑ x ∈ s, w x*(f x)^2 = K)
    (hweighted : ∑ x ∈ s, w x*(z x : ℝ)*(f x)^2 = J) :
    (K-J)/K^2 ≤ ∑ x ∈ s.filter (fun x => z x = 0), w x ∧
    (∑ x ∈ s.filter (fun x => z x = 0), w x) ≤ 1/K := by
  have hs : (∑ x ∈ s.filter (fun x => z x = 0), w x)*K^2 =
      ∑ x ∈ s, (if z x = 0 then w x*K^2 else 0) := by
    rw [sum_mul, sum_filter]
  have lower : K-J ≤ (∑ x ∈ s.filter (fun x => z x = 0), w x)*K^2 := by
    conv_lhs => rw [← hnorm, ← hweighted, ← sum_sub_distrib]
    rw [hs]
    apply sum_le_sum
    intro x hx
    split_ifs with he
    · simp [he, hzero x hx he]
    · have hz : (1 : ℝ) ≤ z x := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he
      have wh := mul_le_mul_of_nonneg_left hz (hw x hx)
      nlinarith [mul_le_mul_of_nonneg_right wh (sq_nonneg (f x))]
  have upper : (∑ x ∈ s.filter (fun x => z x = 0), w x)*K^2 ≤ K := by
    conv_rhs => rw [← hnorm]
    rw [hs]
    apply sum_le_sum
    intro x hx
    split_ifs with he
    · rw [hzero x hx he]
    · exact mul_nonneg (hw x hx) (sq_nonneg _)
  refine ⟨(div_le_iff₀ (sq_pos_of_pos hK)).mpr lower, (le_div_iff₀ hK).mpr ?_⟩
  apply (mul_le_mul_iff_left₀ hK).mp
  nlinarith [upper]

end Erdos396.FiniteKernel
#print axioms Erdos396.FiniteKernel.event_gram_bound
#print axioms Erdos396.FiniteKernel.orthonormal_zero_mass

#print axioms Erdos396.FiniteKernel.integer_zero_sandwich
