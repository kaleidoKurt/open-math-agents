import Mathlib.NumberTheory.ModularForms.LFunction

/-! Uniform strip bounds for the positive-axis Mellin transform.
The endpoint domination argument follows NickBrah's board note 482573
on the rational additive twists in weakBSD.R1.H3.R1.H2.R1.H1. -/

namespace BSDMellinStrip

open Set MeasureTheory Complex
open UpperHalfPlane hiding I

/-- Two integrable endpoint moments give a single bound for the whole closed strip. -/
theorem mellin_strip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℝ → E) {a b : ℝ} (ha : MellinConvergent f (a : ℂ))
    (hb : MellinConvergent f (b : ℂ)) :
    ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖mellin f s‖ ≤ C := by
  let K (s : ℂ) (t : ℝ) := (t : ℂ) ^ (s - 1) • f t
  change IntegrableOn (K a) (Ioi 0) at ha
  change IntegrableOn (K b) (Ioi 0) at hb
  refine ⟨∫ t : ℝ in Ioi 0, (‖K a t‖ + ‖K b t‖), ?_⟩
  intro s hs₁ hs₂
  apply norm_integral_le_of_norm_le (ha.norm.add hb.norm)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  change 0 < t at ht
  change ‖K s t‖ ≤ ‖K a t‖ + ‖K b t‖
  simp only [K, norm_smul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re, ofReal_re]
  rcases le_total t 1 with ht₁ | ht₁
  · exact (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge ht ht₁ (sub_le_sub_right hs₁ 1)) (norm_nonneg _)).trans
      (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _)))
  · exact (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le ht₁ (sub_le_sub_right hs₂ 1)) (norm_nonneg _)).trans
      (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _)))

/-- The completed L-series of every positive-weight cusp form for an arithmetic
subgroup is bounded on each closed vertical strip. -/
theorem cuspForm_strip {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    {k : ℤ} (hk : 0 < k) {F : Type*} [FunLike F ℍ ℂ] [CuspFormClass F Γ k]
    (f : F) (a b : ℝ) :
    ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖ModularForm.Λ hk f s‖ ≤ C := by
  rw [CuspForm.Λ_eq_mellin]
  exact mellin_strip _ ((CuspForm.isStrongFEPair hk f).hasMellin a).1
    ((CuspForm.isStrongFEPair hk f).hasMellin b).1

open ConjAct Matrix Matrix.GeneralLinearGroup ModularForm
open scoped Pointwise

/-- Translating the integration line by a rational number gives an entire
Mellin transform bounded on every closed vertical strip. -/
theorem rational_translate {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    {k : ℤ} (hk : 0 < k) {F : Type*} [FunLike F ℍ ℂ] [CuspFormClass F Γ k]
    (f : F) (q : ℚ) (a b : ℝ) :
    let L := mellin (fun t : ℝ ↦ f ((q : ℝ) +ᵥ ofComplex (I * t)))
    Differentiable ℂ L ∧ ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖L s‖ ≤ C := by
  let g := upperRightHom q
  let G := g.map (Rat.castHom ℝ)
  have : (toConjAct G⁻¹ • Γ).IsArithmetic := by
    simpa [G] using! Subgroup.IsArithmetic.conj Γ g⁻¹
  let Fq := CuspForm.translate f G
  have hG : G = upperRightHom (q : ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G, g, upperRightHom]
  have hdet : G.det.val = 1 := by
    rw [hG]
    simp [upperRightHom, Matrix.det_fin_two]
  have shift (z : ℍ) : G • z = (q : ℝ) +ᵥ z := by
    apply UpperHalfPlane.ext
    rw [coe_smul_of_det_pos (by simp [hdet]), coe_vadd, hG]
    simp [num, denom, upperRightHom, add_comm]
  have hval (z : ℍ) : Fq z = f ((q : ℝ) +ᵥ z) := by
    change (⇑f ∣[k] G) z = _
    rw [slash_apply, shift]
    simp [σ, denom, hG, upperRightHom, Matrix.det_fin_two]
  change Differentiable ℂ _ ∧ _
  simp_rw [← hval]
  rw [← CuspForm.Λ_eq_mellin hk Fq]
  exact ⟨CuspForm.differentiable_Λ hk Fq, cuspForm_strip hk Fq a b⟩

end BSDMellinStrip
