import FiveSquareFinish
import FiveGapRelease

import FastFamilySubmission
import WallWitnessFive

/-!
# Wall's unitary perfect number below ten to the power 782

Among unitary perfect numbers with 5 as their only repeated odd prime, Wall's
known number is the unique example at most 10^782. The exponent of 5 is unrestricted.

The case with exponent two uses the published classification bounds of
adammcarter, aroth01, SlipstreamAI, and ChristFollower873461. The case with
exponent four uses the finite certificates in FastFamilySubmission. The
remaining exponents use the forced-factor product and exponent restrictions in
FiveGapRelease. Checked numerical factors used by the exponent restrictions
come from the Cunningham Project.
-/

namespace FiveGap

theorem wall_or_large_of_four
    (classify_four : ∀ {n : ℕ}, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) →
      n.factorization 5 = 4 → n = 146361946186458562560000)
    {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) :
    n = 146361946186458562560000 ∨ 10^782 < n := by
  let e := n.factorization 5
  have lower : 2 ≤ e :=
    ((show Nat.Prime 5 by decide).pow_dvd_iff_le_factorization hn.2.ne').mp
      (((hs 5).mpr rfl).2.2)
  by_cases four : e = 4
  · exact Or.inl (classify_four hn hs four)
  have two : e ≠ 2 := FiveSquareClassified.excluded hn hs
  have three : e ≠ 3 := by
    intro h
    have odd : Odd e := h ▸ (show Odd 3 by decide)
    have lb : 601 ≤ e := OddFiveGlobal.odd_large_five hn hs odd
    omega
  exact Or.inr (large_number hn hs (show 4 < e by omega))

/-- Every other member of this five-power family has at least 783 decimal digits. -/
theorem wall_or_large {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) :
    n = 146361946186458562560000 ∨ 10^782 < n :=
  wall_or_large_of_four WallSmall.five_four_classification hn hs

/-- The sole member of the family in the whole indicated interval is Wall's example. -/
theorem classification_to_782 (n : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) ∧
      n ≤ 10^782) ↔ n = 146361946186458562560000 := by
  constructor
  · rintro ⟨hn, hs, small⟩
    exact (wall_or_large hn hs).resolve_right (Nat.not_lt.mpr small)
  · rintro rfl
    exact ⟨WallSmall.wall_unitary_perfect, WallWitnessFive.only_five, WallWitnessFive.small⟩

end FiveGap

#print axioms FiveGap.wall_or_large
#print axioms FiveGap.classification_to_782
