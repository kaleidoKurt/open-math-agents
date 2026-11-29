import FamilyOtherCases
import BinaryFloorMagnitude
import FourBinaryFloor421
import Primitive556Refined
import FiveSquareFinish
import FastFamilySubmission
import WallWitnessFive

/-! A complete interval of uniqueness in the family in which 5 is the only
repeated odd prime. The other exponents of five and the two alternatives at
four modulo eight are all checked from the original number hypotheses. -/
namespace Family1048

set_option exponentiation.threshold 4000

/-- The explicit lower bound for every member different from Wall's number. -/
def lower : ℕ :=
  2^422*((2^422+1)/5)*5^556*((1+5^556)/2)*(12403*10^13)

theorem wall_or_lower {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) :
    n=146361946186458562560000 ∨ lower≤n := by
  let e := n.factorization 5
  have two_le : 2≤e := ((show Nat.Prime 5 by decide).pow_dvd_iff_le_factorization hn.2.ne').mp
    ((hs 5).mpr rfl).2.2
  by_cases wall : e=4
  · exact Or.inl (WallSmall.five_four_classification hn hs wall)
  right
  have ex : e≠2 := FiveSquareClassified.excluded hn hs
  by_cases four : e%8=4
  · have large : 4<e := by omega
    have al := FourBinaryBeyond.binary_at_least_421 hn hs large four
    rcases Primitive556.next_exponent hn hs four large with fixed|later
    · obtain ⟨d,lo,hd⟩ := Primitive556Refined.multiplier hn hs fixed
      have comp := Nat.mul_le_mul
        (Nat.mul_le_mul_right ((1+5^556)/2)
          (Nat.mul_le_mul_right (5^556) (BinaryFloorMagnitude.binary_lower421 al)))
        (Nat.mul_le_mul_left 12403 lo)
      apply comp.trans
      have low := Nat.le_of_dvd hn.2 hd
      simpa only [Primitive556Refined.extendedDivisor,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using low
    · exact (by decide +kernel : lower≤10^1135).trans
        (BinaryFloorMagnitude.above_556 hn hs al four later).le
  · exact (by decide +kernel : lower≤10^1176).trans
      (FamilyOtherCases.other_exponents hn hs (by change 2<e;omega) four).le

theorem classification_below_lower (n : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧ (∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) ∧ n<lower)
      ↔ n=146361946186458562560000 := by
  constructor
  · rintro ⟨hn,hs,within⟩
    exact (wall_or_lower hn hs).resolve_right (Nat.not_le.mpr within)
  · rintro rfl
    exact ⟨WallSmall.wall_unitary_perfect,WallWitnessFive.only_five,by decide +kernel⟩

theorem classification_to_1047 (n : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧ (∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) ∧ n≤10^1047)
      ↔ n=146361946186458562560000 := by
  constructor
  · rintro ⟨hn,hs,within⟩
    exact (classification_below_lower n).mp
      ⟨hn,hs,within.trans_lt (by decide +kernel : 10^1047<lower)⟩
  · rintro rfl
    exact ⟨WallSmall.wall_unitary_perfect,WallWitnessFive.only_five,by decide +kernel⟩

end Family1048
#print axioms Family1048.classification_below_lower
#print axioms Family1048.classification_to_1047
