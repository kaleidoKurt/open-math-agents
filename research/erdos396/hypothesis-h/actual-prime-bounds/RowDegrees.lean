import Mathlib

namespace Erdos396.CyclotomicDegrees

/-- Apply with gamma the exponent of the first site, a its cyclotomic degree
and m and n the two complementary products of site exponents. -/
theorem distinct_degrees {gamma a b m n : ℕ} (ha : 0 < a)
    (hlt : a < gamma) (hcop : gamma.Coprime m) (hd : gamma ∣ n) :
    a * m ≠ b * n := by
  intro he
  have hdiv : gamma ∣ a * m := he ▸ hd.trans (dvd_mul_left n b)
  exact (Nat.not_le_of_gt hlt)
    (Nat.le_of_dvd ha (hcop.dvd_of_dvd_mul_right hdiv))

end Erdos396.CyclotomicDegrees

#print axioms Erdos396.CyclotomicDegrees.distinct_degrees
