import SquareDigits

/-! Quantitative control of the singular indices and of the digit position on
regular progressions of the Pell endpoints. All primes, including 2, are allowed. -/
namespace Erdos396.PellSupply

/-- Two ways to lift the same Lucas coefficient bound its order in terms of the index. -/
theorem coefficient_order_le {p b k : ℕ} (hp : p.Prime) (hb : 0 < b)
    (hk : 0 < k) (hit : p ∣ W b) :
    (W k).factorization p ≤ (W b).factorization p + k.factorization p := by
  by_cases hk' : p ∣ W k
  · have left := lift_index hp hb hk hit
    have right := lift_index hp hk hb hk'
    rw [Nat.mul_comm k b] at right
    omega
  · simp [Nat.factorization_eq_zero_of_not_dvd hk']

private theorem double_unit (k : ℕ) : U (2*k) = 1 + 48*(W k)^2 := by
  have hu : U (2*k) = U k * U k + 24 * W k * W k := by
    rw [two_mul]; exact Pell.xn_add _ _ _
  have hn : U k * U k - 24 * W k * W k = 1 := Pell.pell_eq _ _
  rw [hu, show 48*(W k)^2 = 24*W k*W k + 24*W k*W k by ring]
  omega

/-- A fixed first step supplies periods growing by just one factor of p per digit. -/
theorem controlled_periods {p : ℕ} (hp : p.Prime) :
    ∃ b > 0, p ∣ W b ∧ ∀ L : ℕ,
      (W (2*(b*p^L))).factorization p = (W (2*b)).factorization p + L ∧
      ∀ j : ℕ, U (2*(b*p^L)*j) ≡ 1 [MOD p^L] ∧ W (2*(b*p^L)*j) ≡ 0 [MOD p^L] := by
  obtain ⟨b,hb,period⟩ := simultaneous_period p hp.pos
  have hit : p ∣ W b := Nat.modEq_zero_iff_dvd.mp (by simpa using (period 1).2)
  have hit2 : p ∣ W (2*b) := by
    rw [Nat.mul_comm 2 b]
    have h : W b ∣ W (b*2) := Pell.y_mul_dvd _ _ _
    exact hit.trans h
  refine ⟨b,hb,hit,?_⟩
  intro L
  have hl := lift_index hp hb (pow_pos hp.pos L) hit
  have hl2 := lift_index hp (by omega : 0<2*b) (pow_pos hp.pos L) hit2
  have pow_order : (p^L).factorization p = L := by simp [Nat.factorization_pow, hp.factorization_self]
  rw [pow_order] at hl hl2
  refine ⟨by simpa only [Nat.mul_assoc] using hl2, ?_⟩
  intro j
  have pos : 0<W (b*p^L) := (Nat.mul_pos hb (pow_pos hp.pos _)).trans_le (Pell.yn_ge_n _ _)
  have hd : p^L ∣ W (b*p^L) := (hp.pow_dvd_iff_le_factorization pos.ne').mpr (by omega)
  have divy : p^L ∣ W (b*p^L*j) := hd.trans (Pell.y_mul_dvd (a:=5) (by decide) _ _)
  rw [Nat.mul_assoc 2]
  constructor
  · rw [double_unit]
    have zero := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (divy.trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0))) 48)
    simpa using zero.add_left 1
  · apply Nat.modEq_zero_iff_dvd.mpr
    rw [Nat.mul_comm 2]
    have h : W (b*p^L*j) ∣ W (b*p^L*j*2) := Pell.y_mul_dvd _ _ _
    exact divy.trans h

/-- A large order in the critical coefficient forces divisibility of the index itself. -/
theorem critical_index_divisible {p b r L : ℕ} (hp : p.Prime) (hb : 0<b)
    (hit : p ∣ W b) (hr : 0<r) (high : L ≤ (W (4*r)).factorization p) :
    p^(L-((W b).factorization p+(4:ℕ).factorization p)) ∣ r := by
  have le := coefficient_order_le hp hb (by omega : 0 < 4*r) hit
  rw [Nat.factorization_mul (by decide : (4:ℕ) ≠ 0) hr.ne',Finsupp.add_apply] at le
  exact (hp.pow_dvd_iff_le_factorization hr.ne').mpr (by omega)

end Erdos396.PellSupply

#print axioms Erdos396.PellSupply.coefficient_order_le
#print axioms Erdos396.PellSupply.controlled_periods
#print axioms Erdos396.PellSupply.critical_index_divisible
