import WindowExceptions

namespace Erdos396.IntervalDeficiency
open Finset
open scoped Classical

/-- A power law at the origin keeps its exponent uniformly over ALL translated
intervals and simultaneously over the three local binomial conditions. -/
theorem window_power_bound {p : ℕ} (hp : p.Prime) {β C : ℝ} (hβ : 0≤β) (hC : 0≤C)
    (horigin : ∀ X : ℕ, 0<X → (((range X).filter (fun r => carries p r < r.factorization p)).card : ℝ)
      ≤ C * (X:ℝ)^β) (A H L : ℕ) (hL : 0<L) (hH : 0<H) :
    (((range H).filter (fun i => localFailure p (A+i) L)).card : ℝ) ≤
      (L+1:ℝ) * (C*((p^(slack L+1):ℕ):ℝ)^β+1) * (H:ℝ)^β := by
  let w := Nat.log p H+1
  have hn := window_exception_count hp A H L w hL (Nat.lt_pow_succ_log_self hp.one_lt H).le
  have hcast : (((range H).filter (fun i => localFailure p (A+i) L)).card : ℝ) ≤
      ((L:ℝ)+1)*((((range (p^(w+slack L))).filter (fun r => carries p r < r.factorization p)).card:ℝ)+1) := by
    exact_mod_cast hn
  have hpow : p^(w+slack L) ≤ p^(slack L+1)*H := by
    have hw : w+slack L = slack L+1+Nat.log p H := by dsimp [w]; omega
    rw [hw,pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self p hH.ne')
  have hpR : ((p^(w+slack L):ℕ):ℝ) ≤ ((p^(slack L+1):ℕ):ℝ)*(H:ℝ) := by exact_mod_cast hpow
  have hmono := Real.rpow_le_rpow (show 0≤((p^(w+slack L):ℕ):ℝ) by positivity) hpR hβ
  rw [Real.mul_rpow (by positivity) (by positivity)] at hmono
  have hsite := (horigin _ (pow_pos hp.pos _)).trans (mul_le_mul_of_nonneg_left hmono hC)
  have h1 := Real.one_le_rpow (show 1≤(H:ℝ) by exact_mod_cast hH) hβ
  calc
    _ ≤ _ := hcast
    _ ≤ ((L:ℝ)+1)*(C*(((p^(slack L+1):ℕ):ℝ)^β*(H:ℝ)^β)+(H:ℝ)^β) := by gcongr
    _ = _ := by ring

end Erdos396.IntervalDeficiency
#print axioms Erdos396.IntervalDeficiency.window_power_bound
