import RelativeWindow

namespace Erdos396.Relative
open Finset

theorem period_pos (M d : ℕ) : 0 < period M d :=
  prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primesLE hp).pos _

theorem period_factorization (M d : ℕ) :
    period M d = (∏ p ∈ Nat.primesLE (2*M), p^(d.factorization p)) *
      Nat.lcmUpto M ^ 2 * primorial (2*M) := by
  let P := Nat.primesLE (2*M)
  have hm : Nat.primesLE M ⊆ P := by
    intro p hp
    obtain ⟨hlt,prime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨by omega,prime⟩
  have hl : (∏ p ∈ P, p^(Nat.log p M)) = Nat.lcmUpto M := by
    rw [Nat.lcmUpto_eq_prod_pow_log]
    symm
    apply prod_subset hm
    intro p hp hnot
    have hpr := Nat.prime_of_mem_primesLE hp
    have hlt : M < p := by by_contra! h; exact hnot (Nat.mem_primesLE.mpr ⟨h,hpr⟩)
    simp [Nat.log_of_lt hlt]
  change (∏ p ∈ P, p^(bandExponent M d p)) = _
  calc
    _ = ∏ p ∈ P, (p^(d.factorization p))*(p^(Nat.log p M))^2*p := by
      apply prod_congr rfl
      intro p _
      rw [bandExponent,pow_succ,pow_add,Nat.mul_comm 2,pow_mul]
    _ = _ := by
      rw [prod_mul_distrib,prod_mul_distrib,prod_pow,hl,primorial_eq_prod_primesLE]

private theorem partial_factor_product (P : Finset ℕ) (d : ℕ) (hd : 0 < d) :
    (∏ p ∈ P, p^(d.factorization p)) ∣ d := by
  let S := P ∩ d.primeFactors
  have he : (∏ p ∈ S, p^(d.factorization p))=∏ p ∈ P, p^(d.factorization p) := by
    apply prod_subset inter_subset_left
    intro p hp hn
    have hi : p ∉ d.primeFactors := fun h => hn (mem_inter.mpr ⟨hp,h⟩)
    have hz : d.factorization p = 0 := by
      apply Finsupp.notMem_support_iff.mp
      simpa [Nat.support_factorization] using hi
    simp [hz]
  rw [←he]
  exact (prod_dvd_prod_of_subset S d.primeFactors _ inter_subset_right).trans
    (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hd.ne').symm)

theorem period_dvd (M d : ℕ) (hd : 0 < d) :
    period M d ∣ d * Nat.lcmUpto M^2 * primorial (2*M) := by
  rw [period_factorization]
  exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right (partial_factor_product _ d hd) _) _

/-- Explicit bound of the form log d + O(M), uniform also in the starting point. -/
theorem log_period_bound (M d : ℕ) (hd : 0 < d) :
    Real.log (period M d) ≤ Real.log d + (4*Real.log 4+8)*M := by
  have hpos := period_pos M d
  have hh := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hd (pow_pos (Nat.lcmUpto_pos M) 2))
    (primorial_pos _)) (period_dvd M d hd)
  have hlog := Real.log_le_log (by exact_mod_cast hpos : 0 < (period M d : ℝ)) (by exact_mod_cast hh :
    (period M d : ℝ) ≤ (d:ℝ)*(Nat.lcmUpto M:ℝ)^2*(primorial (2*M):ℝ))
  rw [Real.log_mul (mul_ne_zero (by exact_mod_cast hd.ne') (pow_ne_zero _ (by exact_mod_cast (Nat.lcmUpto_pos M).ne'))) (by exact_mod_cast (primorial_pos _).ne'),
    Real.log_mul (by exact_mod_cast hd.ne') (pow_ne_zero _ (by exact_mod_cast (Nat.lcmUpto_pos _).ne')),
    Real.log_pow,←Chebyshev.psi_eq_log_lcmUpto] at hlog
  have hpsi := Chebyshev.psi_le_const_mul_self (x := (M:ℝ)) (by positivity)
  have hpr := Real.log_le_log (by exact_mod_cast primorial_pos (2*M) : (0:ℝ)<primorial (2*M))
    (by exact_mod_cast primorial_le_four_pow (2*M) : (primorial (2*M):ℝ) ≤ (4:ℝ)^(2*M))
  rw [Real.log_pow] at hpr
  push_cast at hpr hlog
  linarith

/-- An AP of width-M descending witnesses longer than d times the explicit
width constant contains a full width-M self-run. -/
theorem extract_width (M a d : ℕ) (hd : 0 < d)
    (h : ∀ t < d*Nat.lcmUpto M^2*primorial (2*M), M ≤ a+d*t ∧
      (a+d*t).descFactorial M ∣ (a+d*t).centralBinom) :
    ∃ t < period M d, ∀ j < M, a+d*t-j ∣ (a+d*t-j).centralBinom := by
  obtain ⟨t,ht,hh⟩ := exact_width_class M a d hd
  have hmax := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hd (pow_pos (Nat.lcmUpto_pos M) 2))
    (primorial_pos _)) (period_dvd M d hd)
  obtain ⟨hn,hw⟩ := h t (ht.trans_le hmax)
  have hh0 := hh 0
  simp only [Nat.mul_zero,Nat.add_zero] at hh0
  exact ⟨t,ht,hh0 hn hw⟩

end Erdos396.Relative
#print axioms Erdos396.Relative.period_dvd
#print axioms Erdos396.Relative.log_period_bound
#print axioms Erdos396.Relative.extract_width
