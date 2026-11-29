import Mathlib

/-! # Rational carry bands from fixed real intervals for prime sizes -/
namespace Erdos396.BalancedRows
open Polynomial Filter
open scoped Topology

/-- The bounds and integer band are fixed independently of the parameter. -/
structure Box (D : ℕ) (α : ℝ) where
  lo : ℝ
  hi : ℝ
  band : ℕ
  positive : 0 < lo
  nonempty : lo < hi
  below : ((band : ℝ)+1/2)*hi^D < α
  above : α < ((band : ℝ)+1)*lo^D

theorem eval_scale (E : ℤ[X]) (hE : 0 < E.natDegree) :
    Tendsto (fun t : ℕ => ((E.eval (t:ℤ)).natAbs : ℝ) / (t:ℝ)^E.natDegree)
      atTop (𝓝 (E.leadingCoeff.natAbs : ℝ)) := by
  let F := E.map (Int.castRingHom ℝ)
  let M : ℝ[X] := X^E.natDegree
  have h0 : E≠0 := by rintro rfl; simp at hE
  have hdeg : F.degree = M.degree := by
    simp [F,M,Polynomial.degree_map_eq_of_injective,Int.cast_injective,
      Polynomial.degree_eq_natDegree h0]
  have h := (F.div_tendsto_atTop_leadingCoeff_div_of_degree_eq M hdeg).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h' := h.abs
  simpa [F,M,Function.comp_def,Polynomial.eval_map,Polynomial.eval₂_at_apply,
    Polynomial.leadingCoeff_map_of_injective,Int.cast_injective,abs_div,abs_of_nonneg,
    Nat.cast_natAbs, Int.cast_abs] using h'

private theorem mark_of_band {n q a : ℕ}
    (lo : (2*a+1)*q ≤ 2*n) (hi : n < (a+1)*q) : q ≤ 2*(n%q) := by
  have low : a*q ≤ n := by nlinarith
  have hdiv : n/q=a := Nat.div_eq_of_lt_le low hi
  have := Nat.mod_add_div n q
  rw [hdiv, Nat.mul_comm q a] at this
  nlinarith

/-- A prime in this interval obtains a carry at the endpoint degree. The
hypothesis only bounds p/t between two fixed real numbers. -/
theorem Box.eventually_mark {E : ℤ[X]} (hE : 0 < E.natDegree)
    (J : Box E.natDegree (E.leadingCoeff.natAbs:ℝ)) :
    ∀ᶠ t : ℕ in atTop, ∀ p : ℕ, J.lo*(t:ℝ) < p → (p:ℝ) < J.hi*t →
      p^E.natDegree ≤ 2*((E.eval (t:ℤ)).natAbs % p^E.natDegree) := by
  have h := eval_scale E hE
  filter_upwards [h.eventually (eventually_gt_nhds J.below), h.eventually (eventually_lt_nhds J.above),
    eventually_gt_atTop (0:ℕ)] with t hlow hhigh ht
  intro p hpl hph
  have htR : 0 < (t:ℝ) := by exact_mod_cast ht
  have hlo : 0 < J.lo*(t:ℝ) := mul_pos J.positive htR
  have hpR := hlo.trans hpl
  have boundL := (lt_div_iff₀ (pow_pos htR E.natDegree)).mp hlow
  have boundH := (div_lt_iff₀ (pow_pos htR E.natDegree)).mp hhigh
  have h1 := pow_le_pow_left₀ hpR.le hph.le E.natDegree
  have h2 := pow_le_pow_left₀ hlo.le hpl.le E.natDegree
  rw [mul_pow] at h1 h2
  have br : 0 ≤ (J.band:ℝ) := by positivity
  have l := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (J.band:ℝ)+1/2 by positivity)
  have u := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (J.band:ℝ)+1 by positivity)
  apply mark_of_band (a:=J.band)
  · have hh : (2*(J.band:ℝ)+1)*(p:ℝ)^E.natDegree ≤ 2*((E.eval (t:ℤ)).natAbs : ℝ) := by
      nlinarith only [l,boundL]
    exact_mod_cast hh
  · have hh : ((E.eval (t:ℤ)).natAbs : ℝ) < ((J.band:ℝ)+1)*(p:ℝ)^E.natDegree := by
      nlinarith only [u,boundH]
    exact_mod_cast hh

#print axioms Box.eventually_mark
end Erdos396.BalancedRows
