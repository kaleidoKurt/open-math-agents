import Mathlib

/-! Doubling carries at residues whose doubled sum is minus one. -/

namespace WindowDenominators
open Finset

theorem reflected_level {m s q : ℕ} (hq : 0 < q) (h : q ∣ 2*(m+s)+1) :
    q ≤ 2*(s%q) ↔ q ≤ 2*(m%q) := by
  have split : 2*(m+s)+1 = 2*(m%q+s%q)+1 + q*(2*(m/q+s/q)) := by
    calc
      _ = 2*((m%q+q*(m/q))+(s%q+q*(s/q)))+1 := by rw [Nat.mod_add_div,Nat.mod_add_div]
      _ = _ := by ring
  rw [split] at h
  obtain ⟨c,hc⟩ := (Nat.dvd_add_iff_left (dvd_mul_right q _)).mpr h
  have hm := Nat.mod_lt m hq
  have hs := Nat.mod_lt s hq
  have hbound : c ≤ 3 := by
    by_contra! hh
    have hfour := Nat.mul_le_mul_left q hh
    omega
  interval_cases c <;> simp only [Nat.mul_zero, Nat.mul_succ] at hc <;> omega

/-- Reflection through a sufficiently deep prime power transfers every carry of s to m. -/
theorem reflected_centralBinom {m s p h : ℕ} (hp : p.Prime)
    (hsmall : 2*s < p^h) (hdiv : p^h ∣ 2*(m+s)+1) :
    s.centralBinom.factorization p ≤ m.centralBinom.factorization p := by
  let top := max (Nat.log p (s+s)) (Nat.log p (m+m))+1
  have hsmallLog : Nat.log p (s+s) < top := Nat.lt_succ_of_le (le_max_left ..)
  have hlargeLog : Nat.log p (m+m) < top := Nat.lt_succ_of_le (le_max_right ..)
  simp only [Nat.centralBinom_eq_two_mul_choose,two_mul]
  rw [Nat.factorization_choose' hp hsmallLog,Nat.factorization_choose' hp hlargeLog]
  apply card_le_card
  intro i hi
  obtain ⟨hib,hcarry⟩ := mem_filter.mp hi
  have hiu : i ≤ h := by
    by_contra! hbig
    have hpge := Nat.pow_le_pow_right hp.pos hbig.le
    have hmod := Nat.mod_le s (p^i)
    omega
  have carry_at_s : p^i ≤ 2*(s%p^i) := by simpa only [two_mul] using hcarry
  have carry_at_m := (reflected_level (pow_pos hp.pos i)
    ((Nat.pow_dvd_pow p hiu).trans hdiv)).mp carry_at_s
  exact mem_filter.mpr ⟨hib, by simpa only [two_mul] using carry_at_m⟩

end WindowDenominators

#print axioms WindowDenominators.reflected_level
#print axioms WindowDenominators.reflected_centralBinom
