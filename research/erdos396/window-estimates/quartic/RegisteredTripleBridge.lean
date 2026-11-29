import OMAReductions.R_Erdos727_erdos_727_R1
/-! Independent checks for the registered progression and its factorial-to-carry bridge. -/
open Finset OMA.R_Erdos727_erdos_727_R1
namespace LandAudit
def targetN (u : ℕ) : ℕ := 210 * (93 + (3705664).factorial * u)^2 + 391 * (93 + (3705664).factorial * u) + 179

theorem ap_mismatch (u : ℕ) : (93 + (3705664).factorial * u) % 11 = 5 := by
  have hd : 11 ∣ (3705664).factorial := Nat.dvd_factorial (by decide) (by decide)
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd u)]

theorem modulus_mismatch : ∃ p : ℕ, p.Prime ∧ 1000 < p ∧ p ∣ (3705664).factorial := by
  exact ⟨1009, by norm_num, by decide, Nat.dvd_factorial (by decide) (by decide)⟩

theorem fixed_progression_bridge
    (h : {u : ℕ | ((targetN u + 3).factorial)^2 ∣ (2 * targetN u).factorial}.Infinite) :
    OMA.R_Erdos727_erdos_727_R1.H3 := by
  apply h.mono
  intro u hu
  let n := targetN u
  let W := ∏ i ∈ Icc 1 3, (n+i)
  change ((n+3).factorial)^2 ∣ (2*n).factorial at hu
  change ∀ p ∈ W.primeFactors, 3705664 < p → 2 * W.factorization p ≤ _
  intro p hp _
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hid : (2*n).factorial = (2*n).choose n * n.factorial^2 := by
    have hc := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
    rw [show 2*n-n=n by omega] at hc
    rw [← hc]
    ring
  rw [hid, factorial_eq_prod_mul, mul_pow] at hu
  have hh : W^2 ∣ (2*n).choose n := Nat.dvd_of_mul_dvd_mul_right (pow_pos (Nat.factorial_pos n) 2) hu
  have hn : W ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi => by have := (mem_Icc.mp hi).1; omega
  have hc : (2*n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hh' := (Nat.factorization_prime_le_iff_dvd (pow_ne_zero 2 hn) hc).mpr hh p hp'
  rw [Nat.factorization_pow, kummer n p hp'] at hh'
  exact hh'
#print axioms fixed_progression_bridge
end LandAudit
