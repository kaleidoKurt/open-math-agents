import Mathlib

open Filter

namespace Erdos396.Progression

/-- At some width the number of possible prime labels is smaller than the
number of disjoint blocks of the prescribed positive length. -/
theorem exists_width (L : ℕ) (hL : 0 < L) :
    ∃ M : ℕ, L ≤ M ∧ 6 ≤ M ∧ (2*M).primeCounting < M / L := by
  obtain ⟨x, hx⟩ := eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))
  obtain ⟨y, hy⟩ := eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_ge_atTop
      (2 * (L : ℝ) * (Real.log 4 + 1) + 1))
  obtain ⟨N, hN⟩ := exists_nat_ge (max x y)
  let q := N + 6
  let M := L * q
  have hq : 6 ≤ q := by dsimp [q]; omega
  have hqM : q ≤ M := Nat.le_mul_of_pos_left q hL
  have hLM : L ≤ M := Nat.le_mul_of_pos_right L (by omega : 0 < q)
  have hNM : N ≤ 2*M := by dsimp [q] at hqM; omega
  have hbig : max x y ≤ ((2*M : ℕ) : ℝ) := hN.trans (by exact_mod_cast hNM)
  have hpc := hx (↑(2*M : ℕ)) ((le_max_left _ _).trans hbig)
  have hlog := hy (↑(2*M : ℕ)) ((le_max_right _ _).trans hbig)
  rw [Nat.floor_natCast] at hpc
  have hlog' : 2 * (L : ℝ) * (Real.log 4 + 1) < Real.log (↑(2*M : ℕ)) := by
    linarith only [hlog]
  have hpos : 0 < Real.log (↑(2*M : ℕ)) :=
    lt_of_le_of_lt (by positivity) hlog'
  have hcount : (((2*M).primeCounting : ℕ) : ℝ) < (q : ℝ) := by
    refine hpc.trans_lt ((div_lt_iff₀ hpos).mpr ?_)
    calc
      (Real.log 4 + 1) * (↑(2*M : ℕ) : ℝ)
          = (q : ℝ) * (2 * (L : ℝ) * (Real.log 4 + 1)) := by
              dsimp only [M]
              push_cast
              ring
      _ < _ := mul_lt_mul_of_pos_left hlog'
        (by exact_mod_cast (show 0 < q by omega) : (0 : ℝ) < q)
  refine ⟨M, hLM, hq.trans hqM, ?_⟩
  have hdiv : M / L = q := Nat.mul_div_cancel_left q hL
  rw [hdiv]
  exact_mod_cast hcount

end Erdos396.Progression

#print axioms Erdos396.Progression.exists_width
