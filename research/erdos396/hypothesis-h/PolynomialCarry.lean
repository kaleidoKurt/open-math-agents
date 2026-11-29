import ResidueCarry

open Filter Polynomial Topology
namespace Erdos396.Hypothesis

/-- The exceptional finite parameter range depends only on the fixed polynomial
data, even if the normalized prime value and the site vary arbitrarily.
No assumption on the distribution of prime values is needed here. -/
theorem eventual_quotient_carry (f H : ℤ[X]) (hH : H.Monic)
    {M A b : ℤ} (hM : 0<M) (hb : b ≠ 0) {e : ℕ} (he : 0<e) :
    ∀ᶠ z : ℕ in atTop, ∀ s p : ℕ, p.Prime →
      M*s=A*f.eval (z:ℤ) → H.eval (z:ℤ)=b*p →
      M < 2*((A*b^e*(f /ₘ (H^e)).eval (z:ℤ))%M) →
      p^e ≤ 2*(s%p^e) ∧ 1 ≤ s.centralBinom.factorization p := by
  let R := f %ₘ (H^e)
  let g := Int.castRingHom ℝ
  have hg : Function.Injective g := Int.cast_injective
  have hdeg : (R.map g).degree < ((H^e).map g).degree := by
    rw [degree_map_eq_of_injective hg,degree_map_eq_of_injective hg]
    exact degree_modByMonic_lt f (hH.pow e)
  have hz : Tendsto (fun z : ℕ => g (z:ℤ)) atTop atTop := by
    simpa [g] using (tendsto_natCast_atTop_atTop (R := ℝ))
  have hratio := ((R.map g).div_tendsto_atTop_zero_of_degree_lt ((H^e).map g) hdeg).comp hz
  have hratio2 : Tendsto (fun z : ℕ => g (R.eval (z:ℤ)) / (g (H.eval (z:ℤ)))^e) atTop (𝓝 0) := by
    change Tendsto (fun z : ℕ => (R.map g).eval (g (z:ℤ)) / ((H^e).map g).eval (g (z:ℤ))) atTop (𝓝 0) at hratio
    simpa only [eval_map_apply,eval_pow,map_pow] using hratio
  have hs : Tendsto (fun z : ℕ => (2*(A:ℝ)*(b:ℝ)^e)*
      (((R.eval (z:ℤ) : ℤ) : ℝ)/((H.eval (z:ℤ) : ℤ) : ℝ)^e)) atTop (𝓝 0) := by
    simpa [g] using hratio2.const_mul (2*(A:ℝ)*(b:ℝ)^e)
  have hbound := Metric.tendsto_nhds.mp hs 1 (by norm_num)
  filter_upwards [hbound] with z hz
  intro s p hp hsite hnorm hres
  have hdiv : f.eval (z:ℤ)=(H.eval (z:ℤ))^e*(f /ₘ (H^e)).eval (z:ℤ) + R.eval (z:ℤ) := by
    have h := congrArg (Polynomial.eval (z:ℤ)) (modByMonic_add_div f (H^e))
    simpa [R,add_comm,eq_comm] using h
  apply evaluated_quotient hp he hM hsite hdiv hnorm hres
  have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have heval : ((H.eval (z:ℤ) : ℤ) : ℝ)=(b:ℝ)*p := by exact_mod_cast hnorm
  have hnormed : |2*(A:ℝ)*((R.eval (z:ℤ) : ℤ) : ℝ)/(p:ℝ)^e|<1 := by
    rw [Real.dist_eq,sub_zero,heval,mul_pow] at hz
    convert hz using 2
    field_simp
  rw [abs_div,abs_of_pos (pow_pos hp' e),div_lt_one (pow_pos hp' e)] at hnormed
  have hr : (2:ℝ) * |(A:ℝ)*((R.eval (z:ℤ) : ℤ) : ℝ)| ≤ (p:ℝ)^e := by
    rw [mul_assoc,abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ))] at hnormed
    exact hnormed.le
  exact_mod_cast hr

#print axioms eventual_quotient_carry
end Erdos396.Hypothesis
