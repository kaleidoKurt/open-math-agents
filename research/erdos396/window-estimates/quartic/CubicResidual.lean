/-
Released under the Apache License, Version 2.0.
-/
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic

/-! The exact remaining central-binomial carry when a prime divides the row and
twice the row is below the cube of the prime. -/

namespace CubicResidual

/-- Only the carry across the second base-`p` digit can contribute. -/
theorem centralBinom_factorization {p q : ℕ} (hp : p.Prime) (hd : p ∣ q)
    (hsize : 2 * q < p ^ 3) :
    q.centralBinom.factorization p = if p ^ 2 ≤ 2 * (q % p ^ 2) then 1 else 0 := by
  have hlog : Nat.log p (q + q) < 3 :=
    Nat.log_lt_of_lt_pow' (by decide) (by simpa only [two_mul] using hsize)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog]
  have levels : Finset.Ico 1 3 = ({1, 2} : Finset ℕ) := by decide
  have hmod := Nat.mod_eq_zero_of_dvd hd
  by_cases h : p ^ 2 ≤ q % p ^ 2 + q % p ^ 2 <;>
    simp [levels, Finset.filter_insert, Finset.filter_singleton, h, hmod, hp.ne_zero, two_mul]

/-- For a positive row, one digit decides whether the full required valuation is supplied. -/
theorem valuation_sufficient_iff {p q : ℕ} (hp : p.Prime) (hq : q ≠ 0)
    (hd : p ∣ q) (hsize : 2 * q < p ^ 3) :
    q.factorization p ≤ q.centralBinom.factorization p ↔ p ^ 2 ≤ 2 * (q % p ^ 2) := by
  rw [centralBinom_factorization hp hd hsize]
  have hpos := hp.factorization_pos_of_dvd hq hd
  split_ifs with h
  · refine ⟨fun _ => h, fun _ => ?_⟩
    by_contra! hge
    have hs : p ^ 2 ∣ q := (hp.pow_dvd_iff_le_factorization hq).mpr (by omega)
    rw [Nat.mod_eq_zero_of_dvd hs, mul_zero] at h
    exact (Nat.pow_pos hp.pos).not_ge h
  · omega

/-- Any prime divisor above the square root of twice the row supplies zero carries. -/
theorem valuation_zero_above_sqrt {p q : ℕ} (hp : p.Prime) (hd : p ∣ q)
    (hsize : 2 * q < p ^ 2) : q.centralBinom.factorization p = 0 := by
  have hcube : p ^ 2 ≤ p ^ 3 := Nat.pow_le_pow_right hp.pos (by decide)
  rw [centralBinom_factorization hp hd (hsize.trans_le hcube),
    Nat.mod_eq_of_lt (by omega : q < p ^ 2), if_neg (Nat.not_le_of_lt hsize)]

theorem derivative_resultant (r : ℤ) :
    (3*r^2-49)^3 - 147*(3*r^2-49)^2 - 1084604 =
      27*(r^3-49*r-240)*(r^3-49*r+240) := by ring

end CubicResidual

#print axioms CubicResidual.centralBinom_factorization
#print axioms CubicResidual.valuation_sufficient_iff
#print axioms CubicResidual.valuation_zero_above_sqrt
#print axioms CubicResidual.derivative_resultant
