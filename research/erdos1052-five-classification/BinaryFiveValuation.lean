import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Factorization.Basic

/-! # The five-part of a binary seed

The exact valuation reduces the positive-exponent case to the natural-number
sum form of the lifting-the-exponent lemma proved in Mathlib's
NumberTheory.Multiplicity by Tian Chen and Mantas Bakšys. -/

namespace BinaryFiveValuation

private theorem period (a : ℕ) : 2^a ≡ 2^(a%4) [MOD 5] := by
  calc
    _ = 2^(a%4)*(2^4)^(a/4) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
    _ ≡ 2^(a%4)*1^(a/4) [MOD 5] := (Nat.ModEq.refl _).mul
      ((show 2^4 ≡ 1 [MOD 5] by decide).pow _)
    _ = _ := by simp

/-- This formula also covers a=0, when the five-part is trivial. -/
theorem exact_valuation (a : ℕ) :
    (2^a+1).factorization 5 = if a%4=2 then 1+(a/2).factorization 5 else 0 := by
  have prime : Nat.Prime 5 := by decide
  by_cases ha : a%4=2
  · rw [if_pos ha]
    have : Fact (Nat.Prime 5) := ⟨prime⟩
    have h := padicValNat.pow_add_pow (p:=5) (x:=4) (y:=1) (by decide : Odd 5)
      (by decide) (by decide) (Nat.odd_iff.mpr (by omega : (a/2)%2=1))
    have eq : 2^a=4^(a/2) := by
      rw [show (4:ℕ)=2^2 by decide,←pow_mul,show 2*(a/2)=a by omega]
    rw [eq,Nat.factorization_def _ prime,Nat.factorization_def _ prime]
    simpa using h
  · rw [if_neg ha]
    apply Nat.factorization_eq_zero_of_not_dvd
    have p := period a
    change 2^a%5=2^(a%4)%5 at p
    have opts : a%4=0 ∨ a%4=1 ∨ a%4=3 := by omega
    rcases opts with r|r|r <;> rw [r] at p <;> norm_num at p <;> omega

/-- Even the exact five-part divides five times the half-index. -/
theorem five_part_dvd (a : ℕ) : 5^((2^a+1).factorization 5) ∣ 5*(a/2) := by
  rw [exact_valuation]
  split_ifs with ha
  · have pos : a/2≠0 := by omega
    have core := ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization pos).mpr
      (le_refl ((a/2).factorization 5))
    rw [pow_add,pow_one]
    exact Nat.mul_dvd_mul_left 5 core
  · simp

/-- The constant 5/2 is sharp, for example already at a=2. -/
theorem sharp_bound {a : ℕ} (ha : 0<a) : 2*5^((2^a+1).factorization 5) ≤ 5*a := by
  by_cases h : 2≤a
  · have le := Nat.le_of_dvd (by omega : 0<5*(a/2)) (five_part_dvd a)
    omega
  · have eq : a=1 := by omega
    subst a
    rw [exact_valuation]
    norm_num

theorem bound {a : ℕ} (ha : 0<a) : 5^((2^a+1).factorization 5) ≤ 5*a := by
  have := sharp_bound ha
  omega

end BinaryFiveValuation
