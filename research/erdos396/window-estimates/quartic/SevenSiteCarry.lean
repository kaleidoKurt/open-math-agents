import Mathlib

/-! Exact carry transport from one occupied row to every nearby endpoint. -/

namespace Erdos396.SevenSiteCarry

/-- A shift smaller than half a base digit preserves the carry at every level
whose modulus is a multiple of the base, when the initial units digit is zero. -/
theorem carry_under_shift {p b s c : ℕ} (hs : 0 < s) (hc : 2*c < p) :
    (p*s ≤ 2*((p*b+c) % (p*s))) ↔ (p*s ≤ 2*((p*b) % (p*s))) := by
  have hsmall : b % s + 1 ≤ s := Nat.mod_lt b hs
  have hbound := Nat.mul_le_mul_left p hsmall
  have hrem : p*(b % s)+c < p*s := by nlinarith
  have hcsmall : c < p*s := by nlinarith
  rw [Nat.add_mod, Nat.mul_mod_mul_left, Nat.mod_eq_of_lt hcsmall, Nat.mod_eq_of_lt hrem]
  constructor
  · intro h
    by_contra! hfail
    have hbase : 2*(b % s) < s := by
      by_contra! hn
      have := Nat.mul_le_mul_left p hn
      nlinarith
    have := Nat.mul_le_mul_left p (show 2*(b % s)+1 ≤ s from hbase)
    nlinarith
  · intro h
    omega

theorem carry_at_prime_power {p z c j : ℕ} (hp : 0 < p) (hd : p ∣ z) (hc : 2*c < p) :
    (p^(j+1) ≤ 2*((z+c) % p^(j+1))) ↔ (p^(j+1) ≤ 2*(z % p^(j+1))) := by
  obtain ⟨b, rfl⟩ := hd
  rw [pow_succ']
  exact carry_under_shift (pow_pos hp _) hc

def a (t : ℚ) : ℚ := (t^2-133)/4
def m (t : ℚ) : ℚ := ((a t)^2-77)/4
def endpoint (t : ℚ) : ℚ := ((m t)^2-1)/24

theorem split_two_signed_factors (t : ℚ) :
    64*(m t+11)=(t^2+2*t-131)*(t^2-2*t-131) ∧
    64*(m t-13)=(t^2+4*t-125)*(t^2-4*t-125) := by
  unfold m a
  constructor <;> ring

theorem occupied_level_two {t r b p i : ℚ} (hi : 24*i+1=r^2) (hb : m t-r=b*p) :
    24*(endpoint t-i)=b^2*p^2+2*r*(m t-r) := by
  unfold endpoint
  linear_combination (m t-r+b*p)*hb-hi

#print axioms carry_under_shift
#print axioms carry_at_prime_power
#print axioms split_two_signed_factors
#print axioms occupied_level_two

end Erdos396.SevenSiteCarry
