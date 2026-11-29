import Mathlib

namespace Erdos396.Population727
open Finset

private theorem two_pow_le_central (M : ℕ) : 2 ^ M ≤ M.centralBinom := by
  induction M with
  | zero => simp
  | succ m ih =>
    apply Nat.le_of_mul_le_mul_left (c := m+1) _ (by omega)
    calc
      (m+1)*2^(m+1) = (2*(m+1)) * 2^m := by ring
      _ ≤ (2*(m+1))*m.centralBinom := Nat.mul_le_mul_left _ ih
      _ ≤ (2*(2*m+1))*m.centralBinom := Nat.mul_le_mul_right _ (by omega)
      _ = (m+1)*(m+1).centralBinom := (Nat.succ_mul_centralBinom_succ m).symm

private theorem central_le_prime_count_power (M : ℕ) (hM : 0 < M) :
    M.centralBinom ≤ (2*M) ^ (2*M).primeCounting := by
  let f p := p ^ M.centralBinom.factorization p
  have reduce : (∏ p ∈ Nat.primesLE (2*M), f p) = M.centralBinom := by
    rw [← M.prod_pow_factorization_centralBinom, Nat.primesLE_eq_filter_range]
    apply Finset.prod_filter_of_ne
    intro p _ h
    contrapose h
    simp [f,Nat.factorization_eq_zero_of_not_prime _ h]
  rw [← reduce]
  calc
    (∏ p ∈ Nat.primesLE (2*M), f p) ≤ ∏ _ ∈ Nat.primesLE (2*M), 2*M :=
      Finset.prod_le_prod' fun _ _ => Nat.pow_factorization_choose_le (by omega : 0 < 2*M)
    _ = _ := by rw [Finset.prod_const, Nat.primesLE_card_eq_primeCounting]

/-- An unconditional obstruction already imposed by the numerical prime-count
test, independent of the arithmetic-progression terms. -/
theorem population_width_exponential {M R : ℕ} (hR : 0 < R)
    (h : (2*M).primeCounting < M/R) : 2 ^ R < 2*M := by
  have hpos : 0 < M/R := (Nat.zero_le _).trans_lt h
  have hM : 0 < M := hR.trans_le (Nat.div_pos_iff.mp hpos).2
  have he : (2*M).primeCounting*R < M :=
    (Nat.mul_lt_mul_of_pos_right h hR).trans_le (Nat.div_mul_le_self M R)
  have hb := (two_pow_le_central M).trans (central_le_prime_count_power M hM)
  apply (Nat.pow_lt_pow_iff_left (n := M) (by omega)).mp
  calc
    (2^R)^M = (2^M)^R := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ ((2*M)^(2*M).primeCounting)^R := Nat.pow_le_pow_left hb R
    _ = (2*M)^((2*M).primeCounting*R) := (pow_mul ..).symm
    _ < (2*M)^M := Nat.pow_lt_pow_right (by omega) he

end Erdos396.Population727

#print axioms Erdos396.Population727.population_width_exponential
