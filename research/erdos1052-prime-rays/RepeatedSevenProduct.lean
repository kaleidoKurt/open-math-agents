import VariableCoreComponents

/-! The contribution of repeated odd prime powers with bases at least seven.
This specializes @ubuwaits's telescoping bound `odd_square_tail` in the
registered R2. The unitary ratio calculation follows its `many_simple_primes`
proof, using @adammcarter's unitary-divisor product formula. -/

namespace RepeatedSevenProduct
open VariableCoreComponents
open OMA.R_Erdos1052_erdos_1052_R2 hiding H1 H2 main

/-- The estimate requires distinct odd bases, which need not be prime. -/
theorem odd_power_bound (T : Finset ℕ) (e : ℕ → ℕ)
    (h : ∀ p ∈ T, 7 ≤ p ∧ Odd p ∧ 2 ≤ e p) :
    (∏ p ∈ T, (1 + ((p : ℚ) ^ e p)⁻¹)) ≤ 12 / 11 := by
  have bound := odd_square_tail T 7 (by decide) (fun p hp => ⟨(h p hp).1, (h p hp).2.1⟩)
  norm_num at bound
  apply le_trans _ bound
  apply Finset.prod_le_prod (fun _ _ => by positivity)
  intro p hp
  have hp7 : (7 : ℚ) ≤ p := by exact_mod_cast (h p hp).1
  exact add_le_add_right (inv_anti₀ (sq_pos_of_pos (by linarith : (0 : ℚ) < p))
    (pow_le_pow_right₀ (by linarith) (h p hp).2.2)) 1

private theorem unitary_ratio {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 := by
  obtain ⟨pos, sum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod pos.ne'] at sum
  have num : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * n := by
    exact_mod_cast sum
  have den : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = n := by
    exact_mod_cast prod_primeFactors_pow_self pos.ne'
  have quot (p : ℕ) (hp : p ∈ n.primeFactors) : 1 + ((p : ℚ) ^ n.factorization p)⁻¹ =
      (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p := by
    have hp0 : 0 < (p : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    field_simp
    ring
  rw [Finset.prod_congr rfl quot, Finset.prod_div_distrib, num, den]
  have nz : (n : ℚ) ≠ 0 := by exact_mod_cast pos.ne'
  field_simp

/-- At binary exponent at least five, some simple odd prime lies outside
3, 5, 19, 37, 73. The repeated odd primes are unrestricted. -/
theorem simple_subset_impossible {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 5 ≤ n.factorization 2) (hs : simple n ⊆ {3, 5, 19, 37, 73}) : False := by
  let A : Finset ℕ := {2, 3, 5, 19, 37, 73}
  let w (p : ℕ) : ℚ := 1 + ((p : ℚ) ^ n.factorization p)⁻¹
  let u (p : ℕ) : ℚ := if p = 2 then 33 / 32 else 1 + (p : ℚ)⁻¹
  have point (p : ℕ) (hp : p ∈ n.primeFactors) : w p ≤ u p := by
    by_cases eq : p = 2
    · subst p
      have h := inv_anti₀ (by norm_num : (0 : ℚ) < 2 ^ 5)
        (pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℚ)) ha)
      norm_num [w, u] at h ⊢
      linarith
    · have pr := Nat.prime_of_mem_primeFactors hp
      have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
      have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast pr.two_le
      have h := inv_anti₀ (by linarith : (0 : ℚ) < p)
        (show (p : ℚ) ≤ (p : ℚ) ^ n.factorization p by
          simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℚ) ≤ p) pos)
      simpa [w, u, eq] using (add_le_add_right h 1)
  have small : (∏ p ∈ n.primeFactors ∩ A, w p) ≤ ∏ p ∈ A, u p := by
    refine (Finset.prod_le_prod (fun _ _ => by dsimp [w]; positivity)
      (fun p h => point p (Finset.mem_inter.mp h).1)).trans ?_
    apply Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
    · intro p h; dsimp [u]; split <;> positivity
    · intro p h hp; dsimp [u]; split <;> norm_num
  have large : (∏ p ∈ n.primeFactors \ A, w p) ≤ 12 / 11 := by
    apply odd_power_bound
    intro p hp
    obtain ⟨m, out⟩ := Finset.mem_sdiff.mp hp
    have pr := Nat.prime_of_mem_primeFactors m
    have nc : p ≠ 2 := fun eq => out (by simp [A, eq])
    have big : 7 ≤ p := by
      by_contra! h
      interval_cases p <;> norm_num [A] at *
    have ne : n.factorization p ≠ 1 := by
      intro eq
      have inside := hs (mem_simple.mpr ⟨pr, nc, eq⟩)
      exact out (Finset.mem_insert_of_mem inside)
    have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors m)
    exact ⟨big, pr.odd_of_ne_two nc, by omega⟩
  have finite : (∏ p ∈ A, u p) = 132 / 73 := by norm_num [A, u]
  have h := mul_le_mul small large (Finset.prod_nonneg (fun _ _ => by dsimp [w]; positivity))
    (show 0 ≤ ∏ p ∈ A, u p by rw [finite]; norm_num)
  rw [Finset.prod_inter_mul_prod_sdiff, finite] at h
  change (∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) ≤ _ at h
  rw [unitary_ratio hn] at h
  norm_num at h

end RepeatedSevenProduct
