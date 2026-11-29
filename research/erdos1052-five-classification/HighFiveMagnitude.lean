import FiveGapRelease
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R2

/-! Decimal size of a unitary perfect number when its only repeated odd
prime is 5 and the exponent of 5 is a multiple of eight.

The two divisibility inputs are the team's FiveGapRelease and the
reduction submitted in #52086. The latter uses Wilfrid Keller's generalized
Fermat factor table, adammcarter's balance, and PianothShaveck's residue
theorem. The numerical estimate below uses only two short integer
comparisons and the laws of powers.
https://github.com/lefttosolve2/open-math-agents/pull/52086
https://github.com/kaleidoKurt/open-math-agents/blob/5d2749d54cfcb5b3ccac428993dadb0760e960d1/research/erdos1052-five-classification/FiveGapRelease.lean
-/
namespace HighFiveMagnitude

private theorem repeat_blocks {b c m n r s : ℕ} (k : ℕ) (pos : 0<c)
    (block : b^m≤c^n) (tail : b^r<c^s) : b^(m*k+r)<c^(n*k+s) := by
  rw [pow_add,pow_add,pow_mul,pow_mul]
  exact Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left block k) tail
    (pow_pos (pow_pos pos n) k)

private theorem use_base_ten {i j : ℕ} (h : 2^(i+1)<5^j) : 2*(10:ℕ)^i<5^(j+i) := by
  calc
    2*(10:ℕ)^i = 2^(i+1)*5^i := by
      rw [show (10:ℕ)=2*5 by decide,mul_pow,pow_succ' (2:ℕ) i,mul_assoc]
    _ < 5^j*5^i := Nat.mul_lt_mul_of_pos_right h (pow_pos (by decide : 0<5) i)
    _ = 5^(j+i) := (pow_add _ _ _).symm

private theorem decimal_comparison : 2*(10:ℕ)^5863385 < 5^8388608 := by
  have block : (2:ℕ)^9297≤5^4004 := by decide +kernel
  have tail : (2:ℕ)^6276<5^2703 := by decide +kernel
  have h := repeat_blocks 630 (by decide : 0<5) block tail
  rw [show (9297*630+6276:ℕ)=5863385+1 by decide,
    show (4004*630+2703:ℕ)=2525223 by decide] at h
  rw [show (8388608:ℕ)=2525223+5863385 by decide]
  exact use_base_ten h

private theorem from_exponent {n e k j : ℕ} (h : 2*10^j<(5:ℕ)^(k+k))
    (low : k≤e) (size : 5^e*(1+5^e)≤2*n) : 10^j<n := by
  have grow := Nat.pow_le_pow_right (by decide : 0<5) low
  apply Nat.lt_of_mul_lt_mul_left (a:=2)
  calc
    2*10^j < 5^(k+k) := h
    _ = 5^k*5^k := pow_add _ _ _
    _ ≤ 5^e*5^e := Nat.mul_le_mul grow grow
    _ ≤ 5^e*(1+5^e) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    _ ≤ 2*n := size

/-- The number has at least 5,863,386 decimal digits. -/
theorem number_above_ten_power {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (he : 8∣n.factorization 5) :
    10^5863385 < n := by
  let e:=n.factorization 5
  have mine : 2≤e := ((show Nat.Prime 5 by decide).pow_dvd_iff_le_factorization hn.2.ne').mp
    (((hs 5).mpr rfl).2.2)
  have d := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R2.high_exponent
    hn hs (FiveGap.high_promote hn hs he)).1
  have low : 4194304≤e := Nat.le_of_dvd (by omega) d
  have size : 5^e*(1+5^e)≤2*n :=
    Nat.le_of_dvd (Nat.mul_pos (by decide) hn.2) (FiveGap.seed_product hn hs)
  have cmp : 2*10^5863385<(5:ℕ)^(4194304+4194304) := by
    rw [show (4194304+4194304:ℕ)=8388608 by decide]
    exact decimal_comparison
  exact from_exponent cmp low size

end HighFiveMagnitude

#print axioms HighFiveMagnitude.number_above_ten_power
