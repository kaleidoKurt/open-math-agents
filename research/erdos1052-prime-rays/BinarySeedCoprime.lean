import Mathlib

/-! Coprimality of the new parts of binary seeds at pairwise coprime odd
multipliers. The argument is the usual gcd identity for odd powers. -/
namespace BinarySeedCoprime

private theorem add_one_dvd (x : ℕ) {k : ℕ} (hk : Odd k) : x+1 ∣ x^k+1 := by
  simpa using hk.nat_add_dvd_pow_add_pow x 1

theorem gcd_odd_powers (x : ℕ) {k l : ℕ} (hk : Odd k) (hl : Odd l) (cp : k.Coprime l) :
    (x^k+1).gcd (x^l+1) = x+1 := by
  let b := (x^k+1).gcd (x^l+1)
  have divides {j : ℕ} (hj : Odd j) (div : b ∣ x^j+1) : orderOf (-(x : ZMod b)) ∣ j := by
    apply orderOf_dvd_of_pow_eq_one
    have h := (ZMod.natCast_eq_zero_iff (x^j+1) b).2 div
    push_cast at h
    rw [hj.neg_pow]
    linear_combination -h
  have both := Nat.dvd_gcd (divides hk (Nat.gcd_dvd_left ..)) (divides hl (Nat.gcd_dvd_right ..))
  rw [cp.gcd_eq_one,Nat.dvd_one] at both
  have one := orderOf_eq_one_iff.mp both
  apply Nat.dvd_antisymm _ (Nat.dvd_gcd (add_one_dvd x hk) (add_one_dvd x hl))
  apply (ZMod.natCast_eq_zero_iff (x+1) b).1
  push_cast
  linear_combination -one

def quotient (g t : ℕ) := (2^(g*t)+1)/(2^g+1)

theorem quotient_mul (g : ℕ) {t : ℕ} (ot : Odd t) : (2^g+1)*quotient g t=2^(g*t)+1 := by
  apply Nat.mul_div_cancel'
  simpa only [←pow_mul] using add_one_dvd (2^g) ot

theorem quotient_coprime (g : ℕ) {k l : ℕ} (hk : Odd k) (hl : Odd l) (cp : k.Coprime l) :
    (quotient g k).Coprime (quotient g l) := by
  have eq := gcd_odd_powers (2^g) hk hl cp
  rw [←pow_mul,←pow_mul,←quotient_mul g hk,←quotient_mul g hl,Nat.gcd_mul_left] at eq
  change (quotient g k).gcd (quotient g l)=1
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^g+1) (eq.trans (Nat.mul_one _).symm)

end BinarySeedCoprime
#print axioms BinarySeedCoprime.gcd_odd_powers
#print axioms BinarySeedCoprime.quotient_coprime
