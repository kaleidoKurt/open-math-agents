/-
Released under the Apache License, Version 2.0.
-/
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! From one missing copy of a prime to factorial-square divisibility. -/

namespace OnePrimeWidthFour

theorem dvd_prime_mul_iff {a b p : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hp : p.Prime) :
    a ∣ p * b ↔ a.factorization p ≤ b.factorization p + 1 ∧
      ∀ q : ℕ, q.Prime → q ≠ p → a.factorization q ≤ b.factorization q := by
  rw [← Nat.factorization_le_iff_dvd ha (mul_ne_zero hp.ne_zero hb)]
  constructor
  · intro h
    constructor
    · have h' := h p
      simpa [Nat.factorization_mul hp.ne_zero hb, hp.factorization_self, add_comm] using h'
    · intro q _ hqp
      have h' := h q
      simpa [Nat.factorization_mul hp.ne_zero hb, hp.factorization, Ne.symm hqp] using h'
  · rintro ⟨hs, ho⟩ q
    by_cases hqp : q = p
    · subst q
      simpa [Nat.factorization_mul hp.ne_zero hb, hp.factorization_self, add_comm] using hs
    · by_cases hq : q.Prime
      · simpa [Nat.factorization_mul hp.ne_zero hb, hp.factorization, Ne.symm hqp] using ho q hq hqp
      · simp [Nat.factorization_eq_zero_of_not_prime a hq]

theorem width_four {n p : ℕ} (hp : p.Prime) :
    ((n + 4).factorial)^2 ∣ p * (2*n).factorial ↔
      (((n + 4).factorial)^2).factorization p ≤ (2*n).factorial.factorization p + 1 ∧
      ∀ q : ℕ, q.Prime → q ≠ p →
        (((n + 4).factorial)^2).factorization q ≤ (2*n).factorial.factorization q :=
  dvd_prime_mul_iff (pow_ne_zero _ (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _) hp

theorem moment_bound {s M : ℝ}
    (h : s * M ≤ 1 + 2*(s-1)^2) (hval : s = 49/40) : M ≤ 881/980 := by
  subst s
  linarith

end OnePrimeWidthFour

#print axioms OnePrimeWidthFour.dvd_prime_mul_iff
#print axioms OnePrimeWidthFour.width_four
#print axioms OnePrimeWidthFour.moment_bound
