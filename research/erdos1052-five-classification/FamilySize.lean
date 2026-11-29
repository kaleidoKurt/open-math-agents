import NumericalGap
import TwoSeedSize
import FourBinaryLowerPublic
import FourSeedMagnitude

/-! # A size gap for every exponent of five

The binary bound, the product preserving both seeds, and the exact integer
comparison are combined with the exponent-two and exponent-four classifications.
Wall's number is verified to satisfy the original numerical hypotheses.
-/
namespace FiveGap

set_option exponentiation.threshold 4000 in
theorem wall_or_seed_minimum {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) :
    n = 146361946186458562560000 ∨ FourSeedMagnitude.minimum43 ≤ n := by
  let e := n.factorization 5
  have lower : 2≤e := ((show Nat.Prime 5 by decide).pow_dvd_iff_le_factorization hn.2.ne').mp
    ((hs 5).mpr rfl).2.2
  by_cases four : e=4
  · exact Or.inl (WallSmall.five_four_classification hn hs four)
  apply Or.inr
  have two : e≠2 := FiveSquareClassified.excluded hn hs
  by_cases large : 600≤e
  · have low := Nat.le_of_dvd (by have := hn.2;omega : 0<2*n) (seed_product hn hs)
    change 5^e*(1+5^e)≤2*n at low
    have p := Nat.pow_le_pow_right (by decide : 0<5) large
    have bound := Nat.mul_le_mul p (Nat.add_le_add_left p 1)
    have exactBound : 2*FourSeedMagnitude.minimum43 ≤ 5^600*(1+5^600) := by decide +kernel
    omega
  have fourMod : e%8=4 := by
    by_contra no
    by_cases odd : Odd e
    · have le : 601≤e := OddFiveGlobal.odd_large_five hn hs odd
      omega
    by_cases twice : e%4=2
    · have le : 674≤e := EvenTwoSieve.lower_bound hn hs twice (by omega : 2<e)
      omega
    have even := Nat.odd_iff.not.mp odd
    have div : 1024∣e := high_promote hn hs (by omega : 8∣e)
    omega
  have greater : 4<e := by omega
  have eb := FiveFourSmallFactors.exponent_lower_bound hn hs fourMod greater
  have ab := FourBinaryLower.binary_at_least_43 hn hs greater fourMod
  exact FourSeedMagnitude.lower_bound43 hn.2 ab eb
    (FiveRemainder.augmented_seed_product hn hs fourMod)

/-- Wall is the unique member below the exact 807-digit integer threshold. -/
theorem classification_below_seed_minimum (n : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧ (∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) ∧
      n < FourSeedMagnitude.minimum43) ↔ n = 146361946186458562560000 := by
  constructor
  · rintro ⟨hn,hs,within⟩
    exact (wall_or_seed_minimum hn hs).resolve_right (Nat.not_le.mpr within)
  · rintro rfl
    exact ⟨WallSmall.wall_unitary_perfect,WallWitnessFive.only_five,by decide +kernel⟩

/-- In particular, every different member has at least 807 decimal digits. -/
theorem classification_to_806 (n : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧ (∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) ∧
      n≤10^806) ↔ n=146361946186458562560000 := by
  constructor
  · rintro ⟨hn,hs,le⟩
    exact (classification_below_seed_minimum n).mp ⟨hn,hs,
      le.trans_lt (by decide +kernel : 10^806 < FourSeedMagnitude.minimum43)⟩
  · rintro rfl
    exact ⟨WallSmall.wall_unitary_perfect,WallWitnessFive.only_five,by decide +kernel⟩

end FiveGap
#print axioms FiveGap.classification_below_seed_minimum
#print axioms FiveGap.classification_to_806
