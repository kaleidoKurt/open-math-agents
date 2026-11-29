import SalofeNamed
import SeededEquivalence
import NamedFixedCutoff

/-! Salofe supplied the needed unconditional width-18 seed in
https://github.com/lefttosolve2/open-math-agents/pull/58665 .
The merged file is kernel-checked verbatim in the sibling audit; the
imported copy has only its final declaration name disambiguated from the
historical OMA.solution used by the old density transfer. -/
namespace Erdos396.After58665
open Erdos396.Seeded
open scoped Classical

theorem registered_seeded_iff_large : SeededH2 ↔ ∀ L ≥ 19, Upper (Large L) := by
  simpa [Salofe58665.width18] using H2_iff_no_seed_or_all_large

theorem registered_seeded_iff_descending : SeededH2 ↔ ∀ L ≥ 19, Upper (Descending L) := by
  simpa [Salofe58665.width18] using H2_iff_no_seed_or_all_descending

theorem registered_seeded_iff_selfRuns : SeededH2 ↔ ∀ L ≥ 19, Upper (SelfRun L) := by
  simpa [Salofe58665.width18] using H2_iff_no_seed_or_all_selfRuns

theorem registered_seeded_iff_squares : SeededH2 ↔ ∀ L ≥ 19, Upper (Square L) := by
  simpa [Salofe58665.width18] using H2_iff_no_seed_or_all_squares

theorem registered_seeded_iff_fixed : SeededH2 ↔ ∀ L ≥ 19, OMA.SeededMovingPrime.FixedCutoff L := by
  rw [registered_seeded_iff_large]
  exact forall_congr' fun L => forall_congr' fun _ => OMA.SeededMovingPrime.anchor_iff_fixed_cutoff L

theorem registered_seeded_iff_factorial : SeededH2 ↔ ∀ L ≥ 19, Upper (fun a =>
    (a+L).factorial^2 ∣ (2*a).factorial) := by
  rw [registered_seeded_iff_squares]
  apply forall_congr'; intro L
  apply forall_congr'; intro _
  have he (a : ℕ) : Square L a ↔ (a+L).factorial^2 ∣ (2*a).factorial := by
    have hw : a.factorial*(a+L).descFactorial L=(a+L).factorial := by
      simpa using Nat.factorial_mul_descFactorial (by omega : L≤a+L)
    have hc : a.factorial^2*a.centralBinom=(2*a).factorial := by
      rw [Nat.centralBinom_eq_two_mul_choose,two_mul]
      simpa only [pow_two,mul_comm,mul_left_comm,mul_assoc] using
        Nat.add_choose_mul_factorial_mul_factorial a a
    rw [←hw,←hc,mul_pow,Nat.mul_dvd_mul_iff_left (by positivity)]
    rfl
  rw [show Square L = (fun a => (a+L).factorial^2 ∣ (2*a).factorial) from funext fun a => propext (he a)]

theorem not_seeded_iff_density_obstruction :
    ¬SeededH2 ↔ ∃ L ≥ 19, ¬Upper (Descending L) := by
  classical
  rw [registered_seeded_iff_descending]
  push Not
  rfl

theorem seeded_implies_original (h : SeededH2) : type_of% @Erdos396.erdos_396 :=
  seed_and_H2_imply_original Salofe58665.width18 h

theorem fixed_cutoffs_imply_original (h : ∀ L ≥ 19, OMA.SeededMovingPrime.FixedCutoff L) :
    type_of% @Erdos396.erdos_396 := seeded_implies_original (registered_seeded_iff_fixed.mpr h)

end Erdos396.After58665
#print axioms Erdos396.After58665.registered_seeded_iff_descending
#print axioms Erdos396.After58665.registered_seeded_iff_fixed
#print axioms Erdos396.After58665.registered_seeded_iff_factorial
#print axioms Erdos396.After58665.not_seeded_iff_density_obstruction
#print axioms Erdos396.After58665.fixed_cutoffs_imply_original
