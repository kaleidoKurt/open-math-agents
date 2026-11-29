import SmallBinaryExclusion
import FiveAdjacent
import TwoSeedSize

/-! A unitary perfect number whose only repeated odd prime is five has at
least 1202 digits whenever the exponent of five is greater than two and
is two modulo four. The exact seed balances of TwoSeed remove one factor
of five from the binary seed. The two exponent bounds are the 42 bound
of FiveRemainder and the 842 bound of FiveAdjacent. Their sieves use the
registered work of adammcarter, b-ionut-r and PianothShaveck. -/

namespace TwoBranchSizes
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

def seedProduct (a e : ℕ) : ℕ :=
  2^a * 5^e * ((2^a+1)/5) * ((1+5^e)/2)

private theorem monotone_product {a b e f : ℕ} (ab : a≤b) (ef : e≤f) :
    seedProduct a e ≤ seedProduct b f := by
  have two := Nat.pow_le_pow_right (by decide : 0<2) ab
  have five := Nat.pow_le_pow_right (by decide : 0<5) ef
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul two five)
    (Nat.div_le_div_right (Nat.add_le_add_right two 1)))
    (Nat.div_le_div_right (Nat.add_le_add_left five 1))

/-- The base product at the two known exponent bounds lies in this exact decade. -/
theorem minimum_decimal_interval :
    let m := seedProduct 42 842
    10^1201 < m ∧ m < 10^1202 := by decide +kernel

theorem two_mod_four_lower_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (el : 2<n.factorization 5) (he : n.factorization 5%4=2) :
    10^1201 < n := by
  have al := FiveRemainder.binary_at_least_42 hn hs el he
  have fl := FiveAdjacent.lower_bound hn hs he el
  have am := EvenMarkedThirteen.all_two_mod_four hn hs el he
  obtain ⟨ps,_,balance⟩ := setup hn hs
  have once := (TwoSeed.seed_units ps balance am he).1
  have divisor := FiveRemainder.two_seed_product hn hs
  dsimp only at divisor
  rw [once,pow_one] at divisor
  exact minimum_decimal_interval.1.trans_le
    ((monotone_product al fl).trans (Nat.le_of_dvd hn.2 divisor))

end TwoBranchSizes
