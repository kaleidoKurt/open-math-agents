import Family1048

/-! Check the literal hypotheses, the two directions including Wall's witness,
the exact numerical decade, and the allowed axioms after a fresh import. -/
example (n : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧ (∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) ∧ n≤10^1047)
      ↔ n=146361946186458562560000 := Family1048.classification_to_1047 n

example (n : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧ (∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) ∧
      n < 2^422*((2^422+1)/5)*5^556*((1+5^556)/2)*(12403*10^13))
      ↔ n=146361946186458562560000 := Family1048.classification_below_lower n

set_option exponentiation.threshold 4000 in
example : 2615097621797763*10^1032 ≤ Family1048.lower ∧
    Family1048.lower < 2615097621797764*10^1032 := by decide +kernel

/-- info: 'Family1048.classification_to_1047' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Family1048.classification_to_1047

/-- info: 'Family1048.classification_below_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Family1048.classification_below_lower
