import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1

/-! Exact extension of a certified descending factorial window by additional terms. -/

namespace WindowExtension

open Nat

/-- The left end can grow by one exactly when the remaining quotient supplies the next term. -/
theorem left_iff (n k : ℕ) (h : n.descFactorial k ∣ n.centralBinom) :
    n.descFactorial (k + 1) ∣ n.centralBinom ↔
      n - k ∣ n.centralBinom / n.descFactorial k := by
  have hD := Nat.pos_of_dvd_of_pos h (Nat.centralBinom_pos n)
  have hQ := Nat.div_mul_cancel h
  rw [Nat.descFactorial_succ]
  conv_lhs => rhs; rw [← hQ]
  exact Nat.mul_dvd_mul_iff_right hD

/-- For a one-step extension to the right, all odd numerator factors cancel. -/
theorem right_iff (n k : ℕ) (h : n.descFactorial k ∣ n.centralBinom) :
    (n + 1).descFactorial (k + 1) ∣ (n + 1).centralBinom ↔
      (n + 1)^2 ∣ 2 * (n.centralBinom / n.descFactorial k) := by
  have hD := Nat.pos_of_dvd_of_pos h (Nat.centralBinom_pos n)
  have hQ := Nat.div_mul_cancel h
  have hc : Nat.Coprime (n + 1) (2*n+1) := by
    rw [show 2*n+1 = n + (n+1) by omega, Nat.coprime_add_self_right]
    simp
  rw [Nat.succ_descFactorial_succ, ← Nat.mul_dvd_mul_iff_left (a := n+1) (by omega),
    Nat.succ_mul_centralBinom_succ]
  conv_lhs => rhs; rw [← hQ]
  rw [show (n+1)*((n+1)*n.descFactorial k) = (n+1)^2 * n.descFactorial k by ring,
    show 2*(2*n+1)*(n.centralBinom / n.descFactorial k * n.descFactorial k) =
      ((2*n+1)*(2*(n.centralBinom / n.descFactorial k))) * n.descFactorial k by ring,
    Nat.mul_dvd_mul_iff_right hD, (hc.pow_left 2).dvd_mul_left]

end WindowExtension
#print axioms WindowExtension.left_iff
#print axioms WindowExtension.right_iff
