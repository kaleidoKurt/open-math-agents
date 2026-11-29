import TopWindow

namespace Erdos396.TopWindow
open Finset

private theorem prime_product_dvd_lcm (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (N : ℕ) :
    (∏ p ∈ P, p^(Nat.log p N)) ∣ Nat.lcmUpto N := by
  let S := P ∩ Nat.primesLE N
  have he : (∏ p ∈ S, p^(Nat.log p N)) = ∏ p ∈ P, p^(Nat.log p N) := by
    apply prod_subset inter_subset_left
    intro p hp hn
    have ht : N < p := by
      by_contra! h
      exact hn (mem_inter.mpr ⟨hp,Nat.mem_primesLE.mpr ⟨h,hP p hp⟩⟩)
    simp [Nat.log_of_lt ht]
  rw [←he,Nat.lcmUpto_eq_prod_pow_log]
  exact prod_dvd_prod_of_subset S (Nat.primesLE N) _ inter_subset_right

theorem period_dvd (L : ℕ) :
    period L ∣ Nat.lcmUpto L * primorial (2*L-3) * Nat.lcmUpto (2*L-3) := by
  let N := 2*L-3
  let P := oddBand L
  have hsub : P ⊆ Nat.primesLE N := erase_subset ..
  have hP : ∀ p ∈ P, p.Prime := fun _ h => Nat.prime_of_mem_primesLE (hsub h)
  have hpr : (∏ p ∈ P, p) ∣ primorial N := by
    rw [primorial_eq_prod_primesLE]
    exact prod_dvd_prod_of_subset P (Nat.primesLE N) id hsub
  change (∏ p ∈ P, p^(Nat.log p L+1+Nat.log p N)) ∣ _
  simp only [pow_add,pow_one,prod_mul_distrib]
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (prime_product_dvd_lcm P hP L) hpr)
    (prime_product_dvd_lcm P hP N)

theorem log_period_bound (L : ℕ) : Real.log (period L) ≤ (5*Real.log 4+12)*L := by
  let N := 2*L-3
  have hpos : 0 < period L := prod_pos fun p h =>
    pow_pos (Nat.prime_of_mem_primesLE (mem_of_mem_erase h)).pos _
  have hmax := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.lcmUpto_pos L) (primorial_pos _))
    (Nat.lcmUpto_pos _)) (period_dvd L)
  have hh := Real.log_le_log (by exact_mod_cast hpos : (0:ℝ)<period L)
    (by exact_mod_cast hmax : (period L:ℝ) ≤ (Nat.lcmUpto L:ℝ)*(primorial N:ℝ)*Nat.lcmUpto N)
  rw [Real.log_mul (mul_ne_zero (by exact_mod_cast (Nat.lcmUpto_pos L).ne')
    (by exact_mod_cast (primorial_pos N).ne')) (by exact_mod_cast (Nat.lcmUpto_pos N).ne'),
    Real.log_mul (by exact_mod_cast (Nat.lcmUpto_pos L).ne') (by exact_mod_cast (primorial_pos N).ne'),
    ←Chebyshev.psi_eq_log_lcmUpto,←Chebyshev.psi_eq_log_lcmUpto] at hh
  have hL := Chebyshev.psi_le_const_mul_self (x:=(L:ℝ)) (by positivity)
  have hN := Chebyshev.psi_le_const_mul_self (x:=(N:ℝ)) (by positivity)
  have hp := Real.log_le_log (by exact_mod_cast primorial_pos N : (0:ℝ)<primorial N)
    (by exact_mod_cast primorial_le_four_pow N : (primorial N:ℝ)≤(4:ℝ)^N)
  rw [Real.log_pow] at hp
  have hn : (N:ℝ) ≤ 2*(L:ℝ) := by exact_mod_cast Nat.sub_le (2*L) 3
  have hlog := mul_le_mul_of_nonneg_right hn (Real.log_nonneg (by norm_num : (1:ℝ)≤4))
  linarith

theorem seven_period : period 7 = 420217875 := by decide
theorem nineteen_period : period 19 = 6584039089087615171944144091875 := by decide

theorem nineteen_from_fifty (a d : ℕ) (hd : 0 < d)
    (h : ∀ t < 6584039089087615171944144091875, 50 ≤ a+d*t ∧
      (a+d*t).descFactorial 50 ∣ (a+d*t).centralBinom) :
    ∃ t < 6584039089087615171944144091875, ∀ j < 19, a+d*t-j ∣ (a+d*t-j).centralBinom := by
  rw [←nineteen_period] at h ⊢
  exact extract_top hd fifty_nineteen h

theorem seven_from_eighteen (a d : ℕ) (hd : 0 < d)
    (h : ∀ t < 420217875, 18 ≤ a+d*t ∧ (a+d*t).descFactorial 18 ∣ (a+d*t).centralBinom) :
    ∃ t < 420217875, ∀ j < 7, a+d*t-j ∣ (a+d*t-j).centralBinom := by
  rw [←seven_period] at h ⊢
  exact extract_top hd eighteen_seven h

theorem seven_from_nineteen (a d : ℕ) (hd : 0 < d)
    (h : ∀ t < 420217875, 19 ≤ a+d*t ∧ (a+d*t).descFactorial 19 ∣ (a+d*t).centralBinom) :
    ∃ t < 420217875, ∀ j < 7, a+d*t-j ∣ (a+d*t-j).centralBinom := by
  rw [←seven_period] at h ⊢
  exact extract_top hd nineteen_seven h

end Erdos396.TopWindow
#print axioms Erdos396.TopWindow.log_period_bound
#print axioms Erdos396.TopWindow.nineteen_from_fifty
#print axioms Erdos396.TopWindow.seven_from_eighteen
#print axioms Erdos396.TopWindow.seven_from_nineteen
