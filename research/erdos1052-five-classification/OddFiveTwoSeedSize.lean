import OddFivePrimeFactors

/-! # A 2067-digit lower bound for the odd-five family from the two seed factors

For a unitary perfect number with 5 as its only repeated odd prime, write
a = v₂(n) and e = v₅(n). When e is odd, the sieve of OddFivePrimeFactors
gives a ≥ 2038, e ≥ 601, a ≡ 2 mod 4, and 5 ∤ a. Thus 5 divides 2^a+1
exactly once. After removing that 5 and the single factor 2 from 1+5^e,
the two-seed divisibility theorem gives 10^2066 < n.

The divisor is an explicit premise of the final theorem. The prior
OddFivePrimeFactors results are by kaleidoKurt's team, building on
Adam M. Carter's registered balance and exponent sieves. -/

namespace OddFiveTwoSeedSize

private theorem periodic {b k m : ℕ} (h : b^k ≡ 1 [MOD m]) (a : ℕ) :
    b^a ≡ b^(a%k) [MOD m] := by
  calc
    b^a = b^(a%k)*(b^k)^(a/k) := by rw [←pow_mul, ←pow_add, Nat.mod_add_div]
    _ ≡ b^(a%k)*1^(a/k) [MOD m] := (Nat.ModEq.refl _).mul (h.pow _)
    _ = _ := by simp

theorem binary_five_once {a : ℕ} (a4 : a%4=2) (a5 : ¬5∣a) :
    (2^a+1).factorization 5=1 := by
  have h5 := periodic (show (2:ℕ)^4 ≡ 1 [MOD 5] by decide) a
  rw [a4] at h5
  change 2^a%5=4 at h5
  have h25 := periodic (show (2:ℕ)^20 ≡ 1 [MOD 25] by decide) a
  change 2^a%25=2^(a%20)%25 at h25
  have classes : a%20=2 ∨ a%20=6 ∨ a%20=14 ∨ a%20=18 := by omega
  have sq : ¬5^2∣2^a+1 := by
    rcases classes with h|h|h|h <;> rw [h] at h25 <;> norm_num at h25 ⊢ <;> omega
  have five : Nat.Prime 5 := by decide
  have nonzero : 2^a+1 ≠ 0 := by positivity
  have low := (five.pow_dvd_iff_le_factorization nonzero (k:=1)).mp
    (by simp only [pow_one]; omega)
  have high : ¬2 ≤ (2^a+1).factorization 5 :=
    fun h => sq ((five.pow_dvd_iff_le_factorization nonzero).mpr h)
  omega

theorem odd_binary_five_once {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (ho : Odd (n.factorization 5)) :
    (2^(padicValNat 2 n)+1).factorization 5=1 := by
  obtain ⟨a,e⟩ := OddFiveGlobal.large_exponents hn hs ho
  have a4 := (OddFiveFamily.restrictions hn hs (by omega) (by omega) ho).2.1
  apply binary_five_once a4
  intro d
  have := OddFiveFinalSieve.large_factor hn hs (by omega) (by omega) ho
    (q:=5) (by decide) d (by decide)
  omega

/-- The product left by the seed divisor after its binary seed loses exactly one five. -/
def seedProduct (a e : ℕ) : ℕ :=
  2^a * 5^e * ((2^a+1)/5) * ((1+5^e)/2)

/-- The precise decade containing the minimum product supplied by the two exponent bounds. -/
theorem minimum_decimal_interval :
    10^2066 < seedProduct 2038 601 ∧ seedProduct 2038 601 < 10^2067 := by
  decide +kernel

theorem seedProduct_mono {a b e f : ℕ} (ab : a≤b) (ef : e≤f) :
    seedProduct a e ≤ seedProduct b f := by
  have two := Nat.pow_le_pow_right (by decide : 0<2) ab
  have five := Nat.pow_le_pow_right (by decide : 0<5) ef
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul two five)
    (Nat.div_le_div_right (Nat.add_le_add_right two 1)))
    (Nat.div_le_div_right (Nat.add_le_add_left five 1))

theorem number_lower_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (ho : Odd (n.factorization 5))
    (divisor :
      let a := padicValNat 2 n
      let e := n.factorization 5
      let beta := (2^a+1).factorization 5
      2^a * 5^e * ((2^a+1)/5^beta) * ((1+5^e)/2) ∣ n) :
    10^2066 < n := by
  obtain ⟨a,e⟩ := OddFiveGlobal.large_exponents hn hs ho
  have once := odd_binary_five_once hn hs ho
  dsimp only at divisor
  rw [once, pow_one] at divisor
  exact minimum_decimal_interval.1.trans_le
    ((seedProduct_mono a e).trans (Nat.le_of_dvd hn.2 divisor))

end OddFiveTwoSeedSize
