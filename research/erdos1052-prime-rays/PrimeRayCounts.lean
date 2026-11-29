import PrimeRayTriple
import UnaryJumpSieve
import FixedCore128

/-! # A prime-chain criterion for the binary exponent at fixed odd powerful core

The finite congruence certificate rules out an infinite prime path
with multipliers 8 and 128. The modulo-five argument also allows
multiplier 2. In @ubuwaits's fixed-core theorem, the exceptional
long simple shifts may therefore exclude every exact multiplier 128.
The two remaining counts are uniformity hypotheses.
-/
namespace PrimeRayCounts

private theorem certified : PrimeRayTransfer.PeriodTest 3 7 323323 :=
  UnaryJumpSieve.eventual_periodic

theorem no_three_seven (p u : ℕ → ℕ) (hp : ∀ i, (p i).Prime)
    (h2 : ∀ i, 2 < p i) (step : ∀ i, p (i+1)+1=2^(u i)*p i)
    (j : ∀ i, u i=3 ∨ u i=7) : False :=
  PrimeRayTransfer.no_pair (by decide : 0<323323) certified p u hp h2
    (fun i => by have := j i;omega) step j

theorem recurring_long_jumps (p u : ℕ → ℕ) (hp : ∀ i, (p i).Prime)
    (h2 : ∀ i, 2 < p i) (hu : ∀ i, 0 < u i) (step : ∀ i, p (i+1)+1=2^(u i)*p i)
    (phase : ∃ s, ∀ i, s ≤ i → u i % 4 = 3) :
    ∀ N, ∃ i, N ≤ i ∧ 11 ≤ u i :=
  PrimeRayTransfer.long_jumps (by decide : 0<323323) certified
    (by intro k hk hr hlt;omega) p u hp h2 hu step phase

theorem three_jump_wellFounded : WellFounded PrimeRayTriple.Step :=
  PrimeRayTriple.wellFounded_of_sieve (by decide : 0<323323) certified

/-- Uniform bounds on Mersenne vertices and the remaining long pure shifts imply
finiteness of the binary exponents, for every fixed odd powerful component. -/
theorem fixed_core_exponent_finiteness :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3.H1 →
    FixedCore128.LongShiftCount → OMA.R_Erdos1052_erdos_1052_R2.H2 :=
  FixedCore128.exponent_finiteness three_jump_wellFounded

end PrimeRayCounts
#print axioms PrimeRayCounts.no_three_seven
#print axioms PrimeRayCounts.recurring_long_jumps
#print axioms PrimeRayCounts.three_jump_wellFounded
#print axioms PrimeRayCounts.fixed_core_exponent_finiteness
