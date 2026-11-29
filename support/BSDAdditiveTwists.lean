import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1
import Mathlib.NumberTheory.ModularForms.LFunction
import Mathlib.NumberTheory.LSeries.Basic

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

/- Identification of rational additive twists on the full half-plane of
absolute convergence. This completes the cusp-form Mellin route suggested
by NickBrah in board note 482573. -/

namespace BSDMellinIdentification

open Complex MeasureTheory Set ModularForm
open UpperHalfPlane hiding I

private noncomputable def phase (r : ℝ) (n : ℕ) : ℂ :=
  exp (2 * Real.pi * I * n * (r : ℂ))

private lemma phase_norm (r : ℝ) (n : ℕ) : ‖phase r n‖ = 1 := by
  simp [phase, norm_exp, mul_re, mul_im]

private lemma translated_qparam (r t : ℝ) (ht : 0 < t) (n : ℕ) :
    Function.Periodic.qParam 1 (r +ᵥ ofComplex (I * t)) ^ n =
      phase r n * Real.exp (-(2 * Real.pi * n) * t) := by
  have ht' : ((ofComplex (I * t) : ℍ) : ℂ) = I * t := by
    rw [ofComplex_apply_of_im_pos (by simpa)]
  rw [Function.Periodic.qParam, coe_vadd, ht', Complex.ofReal_one, div_one,
    ← Complex.exp_nat_mul, phase, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (2 * n * Real.pi * t : ℂ) * I_sq

/-- The Mellin transform along a translated vertical line equals the completed
additive twist, provided the original coefficients are absolutely summable at s. -/
theorem mellin_eq_completed {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    {k : ℤ} {F : Type*} [FunLike F ℍ ℂ] [CuspFormClass F Γ k] (f : F)
    (hper : (1 : ℝ) ∈ Γ.strictPeriods) (c : ℕ → ℂ)
    (hc : ∀ n, (qExpansion 1 f).coeff n = c n) (r : ℝ) {s : ℂ}
    (hs : 0 < s.re) (habs : LSeriesSummable c s) :
    mellin (fun t : ℝ ↦ f (r +ᵥ ofComplex (I * t))) s =
      ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Gamma s *
        LSeries (fun n : ℕ ↦ c n * exp (2 * Real.pi * I * n * (r : ℂ))) s := by
  let d (n : ℕ) := c n * phase r n
  have hc0 : c 0 = 0 := (hc 0).symm.trans (CuspFormClass.qExpansion_coeff_zero f zero_lt_one hper)
  have hp (n : ℕ) : d n = 0 ∨ 0 < 2 * Real.pi * n := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [d, hc0]
    · right; positivity
  have hq (t : ℝ) (ht : 0 < t) : HasSum
      (fun n ↦ d n * Real.exp (-(2 * Real.pi * n) * t))
      (f (r +ᵥ ofComplex (I * t))) := by
    have := ModularForm.hasSum_qExpansion f zero_lt_one hper (r +ᵥ ofComplex (I * t))
    simpa only [hc, translated_qparam r t ht, d, mul_assoc] using this
  have hnorm : Summable (fun n : ℕ ↦ ‖d n‖ / (2 * Real.pi * n) ^ s.re) := by
    apply ((summable_norm_iff.mpr habs).div_const ((2 * Real.pi) ^ s.re)).congr
    intro n
    rw [LSeries.norm_term_eq]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [d, hc0]
    · simp only [hn.ne', if_false, d, norm_mul, phase_norm, mul_one, div_div,
        Real.mul_rpow (show 0 ≤ 2 * Real.pi by positivity) (Nat.cast_nonneg n)]
      rw [mul_comm]
  have H := hasSum_mellin hp hs hq hnorm
  rw [← H.tsum_eq, LSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [LSeries.term_of_ne_zero' (show s ≠ 0 by rintro rfl; simp at hs)]
  change Gamma s * d n / ((2 * Real.pi * n : ℝ) : ℂ) ^ s =
    ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Gamma s * (d n / n ^ s)
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (Nat.cast_nonneg n),
    Complex.cpow_neg, Complex.ofReal_natCast]
  ring

end BSDMellinIdentification

namespace BSDMellinAssembly

open UpperHalfPlane hiding I

/-- A positive-weight cusp form on an arithmetic subgroup with period one
whose positive Fourier coefficients match the elliptic curve's L-series. -/
def HasCuspWitness (E : WeierstrassCurve.Affine ℚ) : Prop :=
  ∃ (k : ℤ), 0 < k ∧ ∃ Γ : Subgroup (GL (Fin 2) ℝ), Γ.IsArithmetic ∧
    (1 : ℝ) ∈ Γ.strictPeriods ∧ ∃ f : CuspForm Γ k,
      ∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

/-- The known absolute-convergence input and the cusp witness imply the
precise parent H1, including continuation of every rational additive twist. -/
theorem exact_H1
    (habs : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1.H1)
    (hmod : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], HasCuspWitness E) :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1.H1 := by
  intro E hE
  refine ⟨habs E, fun r ↦ ?_⟩
  obtain ⟨k, hk, Γ, hΓ, hper, f, hf⟩ := hmod E
  have hcoeff (n : ℕ) : (qExpansion 1 f).coeff n = (E.LFunction n : ℂ) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · rw [CuspFormClass.qExpansion_coeff_zero f zero_lt_one hper]
      simp
    · exact hf n hn
  let L := mellin (fun t : ℝ ↦ f ((r : ℝ) +ᵥ ofComplex (Complex.I * t)))
  obtain ⟨hL, M, hM⟩ := BSDMellinStrip.rational_translate hk f r 0 2
  exact ⟨L, hL, ⟨M, fun s hs ↦ hM s hs.1 hs.2⟩, fun s hs ↦
    BSDMellinIdentification.mellin_eq_completed f hper _ hcoeff r (by linarith) (habs E s hs)⟩

end BSDMellinAssembly
