import OutsideConstants

namespace Erdos396.QuarticFour.OutsideConstants
open Polynomial
open Erdos396.QuarticFour.RationalObstruction

/-- The two rational factors are interchanged by T ↦ -T, up to a scalar. -/
def reflected (F : ℚ[X]) (d : ℚ) : Prop :=
  ∃ (c : ℚ) (G : ℚ[X]), F^2-C d=C c*(G*G.comp (-X))

private theorem even_row {F : ℚ[X]} {d : ℚ} (hr : reflected F d) :
    (F^2-C d).comp (-X)=F^2-C d := by
  obtain ⟨c,G,h⟩ := hr
  rw [h]
  simp [mul_comp,comp_assoc,neg_comp,mul_comm]

private theorem even_from_two_rows {F : ℚ[X]} (hf : F≠0)
    (hp : reflected (F+C 6) 73) (hm : reflected (F-C 6) 73) :
    Even F.natDegree := by
  have h1 := even_row hp
  have h2 := even_row hm
  simp only [sub_comp,pow_comp,add_comp,C_comp] at h1 h2
  have he : F.comp (-X)=F := by
    have ht : (4*C 6)*(F.comp (-X)-F)=0 := by linear_combination h1-h2
    exact sub_eq_zero.mp <| (mul_eq_zero.mp ht).resolve_left (by norm_num)
  have hL := congrArg leadingCoeff he
  rw [comp_neg_X_leadingCoeff_eq] at hL
  apply (neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℚ)≠1)).mp
  exact mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hf) (by simpa using hL)

private theorem square_at_zero {F : ℚ[X]} {d : ℚ} (hF : 0<F.natDegree)
    (hEven : Even F.natDegree) (hr : reflected F d) : IsSquare ((F.eval 0)^2-d) := by
  obtain ⟨c,G,h⟩ := hr
  have hN : (F^2-C d).natDegree=2*F.natDegree := by simp [natDegree_pow]
  have hNZ : F^2-C d≠0 := by intro hh; rw [hh] at hN; simp_all
  have hc : c≠0 := by intro hz; simp [hz] at h; contradiction
  have hg : G≠0 := by intro hz; simp [hz] at h; contradiction
  have hg' : G.comp (-X)≠0 := fun hh => hg (comp_neg_X_eq_zero_iff.mp hh)
  have hd := hN
  rw [h,natDegree_C_mul hc,natDegree_mul hg hg',natDegree_comp] at hd
  simp only [natDegree_neg,natDegree_X,mul_one] at hd
  have he : Even G.natDegree := (show F.natDegree=G.natDegree by omega) ▸ hEven
  have hF2 : 0<(F^2).degree := natDegree_pos_iff_degree_pos.mp (by rw [natDegree_pow]; omega)
  have hL := congrArg leadingCoeff h
  rw [leadingCoeff_sub_of_degree_lt (lt_of_le_of_lt degree_C_le hF2),leadingCoeff_pow,
    leadingCoeff_mul,leadingCoeff_C,leadingCoeff_mul,comp_neg_X_leadingCoeff_eq,
    he.neg_one_pow,one_mul] at hL
  have hG : G.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr hg
  have hc' : c=(F.leadingCoeff/G.leadingCoeff)^2 := by
    field_simp
    linear_combination -hL
  refine ⟨F.leadingCoeff/G.leadingCoeff*G.eval 0,?_⟩
  have hv := congrArg (eval 0) h
  simp [eval_comp] at hv
  rw [hv,hc']
  ring

/-- Both outside rows force even degree even when the input polynomial is not
assumed to be even. A center obstruction at scalars then rules out the third row. -/
theorem no_three_reflected_of_constants {d : ℚ}
    (h : ∀ B : ℚ, IsSquare ((B+6)^2-73) → IsSquare ((B-6)^2-73) → ¬IsSquare (B^2-d))
    {F : ℚ[X]} (hn : 0<F.natDegree)
    (hp : reflected (F+C 6) 73) (hm : reflected (F-C 6) 73) : ¬reflected F d := by
  have hf : F≠0 := by intro hh; simp [hh] at hn
  have he := even_from_two_rows hf hp hm
  have posp : 0<(F+C 6).natDegree := by simpa using hn
  have posm : 0<(F-C 6).natDegree := by simpa using hn
  have h1 := square_at_zero posp (by simpa using he) hp
  have h2 := square_at_zero posm (by simpa using he) hm
  intro hc
  exact h _ (by simpa using h1) (by simpa using h2) (square_at_zero hn he hc)

theorem no_three_reflected_97 (hE : finiteCurve) {F : ℚ[X]} (hn : 0<F.natDegree)
    (hp : reflected (F+C 6) 73) (hm : reflected (F-C 6) 73) : ¬reflected F 97 :=
  no_three_reflected_of_constants (fun _ => no_three_constants_97 hE) hn hp hm

theorem no_three_reflected_193 (hK : Discriminant193.squareclassInput)
    (hE : Discriminant193.ellipticInput) {F : ℚ[X]} (hn : 0<F.natDegree)
    (hp : reflected (F+C 6) 73) (hm : reflected (F-C 6) 73) : ¬reflected F 193 :=
  no_three_reflected_of_constants (fun _ => no_three_constants_193 hK hE) hn hp hm

#print axioms no_three_reflected_97
#print axioms no_three_reflected_193
end Erdos396.QuarticFour.OutsideConstants
