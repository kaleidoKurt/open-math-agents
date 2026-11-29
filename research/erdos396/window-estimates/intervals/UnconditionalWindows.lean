import SharpOrigin
import ActualWindows

/-! Unconditional uniform, quantitative comparison of descending windows,
self-dividing runs, and factorial-square windows, with the sharp fixed-prime exponents. -/
namespace Erdos396.IntervalDeficiency
open Erdos396.DeficientWords Finset
open scoped Classical
noncomputable section

def windowPrimes (L : ℕ) := (range (2*L+1)).filter Nat.Prime

private def exponents (L : ℕ) := insert 0 ((windowPrimes L).image exponent)

def windowExponent (L : ℕ) : ℝ := (exponents L).max' (insert_nonempty ..)

theorem windowExponent_lt_one (L : ℕ) : windowExponent L < 1 := by
  have hmem : windowExponent L ∈ exponents L := max'_mem _ _
  rcases mem_insert.mp hmem with h|h
  · rw [h]; norm_num
  · obtain ⟨p,hp,he⟩ := mem_image.mp h
    rw [←he]; exact (exponent_bounds (mem_filter.mp hp).2).2

theorem exponent_le_window {p L : ℕ} (hp : p.Prime) (h : p≤2*L) : exponent p ≤ windowExponent L := by
  apply le_max'
  apply mem_insert_of_mem
  exact mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩,rfl⟩

def windowConstant (L : ℕ) : ℝ :=
  ∑ p ∈ windowPrimes L, (L+1:ℝ)*(((2*L+2:ℕ):ℝ)^3*((p^(slack L+1):ℕ):ℝ)^windowExponent L+1)

/-- For every height and every interval size, the three exact arithmetic
assertions disagree at O_L(H^β_L) starts, β_L the maximum fixed-prime exponent. -/
theorem actual_windows_unconditional (A H L : ℕ) (hL : 0<L) (hH : 0<H) :
    (((range H).filter (fun i => actualDisagreement (A+i) L)).card : ℝ) ≤
      windowConstant L * (H:ℝ)^windowExponent L := by
  apply actual_disagreement_of_prime_exponents A H L hL hH exponent
    (windowExponent L) (((2*L+2:ℕ):ℝ)^3) (le_max' _ 0 (mem_insert_self ..)) (by positivity)
    (fun _ hp h => exponent_le_window hp h)
  intro p hp h X hX
  apply (deficient_power_bound hp X hX).trans
  gcongr
  exact_mod_cast (Nat.add_le_add_right h 2)

/-- A convenient version that hides the explicit constant and exponent. -/
theorem exists_uniform_power (L : ℕ) (hL : 0<L) :
    ∃ β C : ℝ, 0≤β ∧ β<1 ∧ ∀ A H : ℕ, 0<H →
      (((range H).filter (fun i => actualDisagreement (A+i) L)).card : ℝ) ≤ C*(H:ℝ)^β :=
  ⟨windowExponent L,windowConstant L,le_max' _ 0 (mem_insert_self ..),windowExponent_lt_one L,
    fun A H hH => actual_windows_unconditional A H L hL hH⟩

end
end Erdos396.IntervalDeficiency
#print axioms Erdos396.IntervalDeficiency.windowExponent_lt_one
#print axioms Erdos396.IntervalDeficiency.actual_windows_unconditional
#print axioms Erdos396.IntervalDeficiency.exists_uniform_power
