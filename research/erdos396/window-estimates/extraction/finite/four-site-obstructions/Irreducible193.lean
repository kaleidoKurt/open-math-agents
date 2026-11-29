import Discriminant193

namespace Erdos396.QuarticFour.Discriminant193
open Polynomial
open Erdos396.QuarticFour.RationalObstruction

/-- A degree-two polynomial evaluated in descending coefficient order. -/
private theorem eval_two {f : ℚ[X]} (h : f.natDegree=2) (t : ℚ) :
    f.eval t = f.coeff 2*t^2+f.coeff 1*t+f.coeff 0 := by
  rw [eval_eq_sum_range' (n:=3) (by omega)]
  simp [Finset.sum_range_succ]
  ring

private theorem normalize_quadratics {A B : ℚ} (hA : A≠0) {f g : ℚ[X]}
    (hf : f.natDegree=2) (hg : g.natDegree=2)
    (hfg : (C A*X^2+C B)^2-C 193=f*g) : quadraticSplit A B 193 := by
  have hv (t : ℚ) := congrArg (eval t) hfg
  simp only [eval_sub, eval_pow, eval_add, eval_mul, eval_C, eval_X] at hv
  simp_rw [eval_two hf, eval_two hg] at hv
  have hl : f.coeff 2*g.coeff 2=A^2 := by
    linear_combination -(hv 2+hv (-2)-4*hv 1-4*hv (-1)+6*hv 0)/24
  have hf2 : f.coeff 2 ≠ 0 := by intro h; rw [h,zero_mul] at hl; exact (pow_ne_zero 2 hA) hl.symm
  have hg2 : g.coeff 2 ≠ 0 := by intro h; rw [h,mul_zero] at hl; exact (pow_ne_zero 2 hA) hl.symm
  refine ⟨A*f.coeff 1/f.coeff 2,A*f.coeff 0/f.coeff 2,
    A*g.coeff 1/g.coeff 2,A*g.coeff 0/g.coeff 2,?_⟩
  intro t
  rw [hv t]
  field_simp
  linear_combination (f.coeff 2*t^2+f.coeff 1*t+f.coeff 0)*
    (g.coeff 2*t^2+g.coeff 1*t+g.coeff 0)*hl

/-- Literal polynomial irreducibility over the rational numbers, conditional
only on the squareclass and Mordell–Weil inputs in the preceding module. -/
theorem irreducible_of_outside_splits (hK : squareclassInput) (hE : ellipticInput)
    {A B : ℚ} (hA : A≠0) (hplus : quadraticSplit A (B+6) 73)
    (hminus : quadraticSplit A (B-6) 73) :
    Irreducible ((C A*X^2+C B)^2-C 193 : ℚ[X]) := by
  let F : ℚ[X] := (C A*X^2+C B)^2-C 193
  change Irreducible F
  have hd : F.natDegree=4 := by
    simp [F, natDegree_pow, natDegree_C_mul_X_pow _ _ hA]
  have hF : F≠0 := by intro h; simp [h] at hd
  have no_one_factor {q : ℚ[X]} (hq : q ∣ F) (hn : q.natDegree=1) : False := by
    have hq0 : q≠0 := by intro h; simp [h] at hn
    obtain ⟨r,hr⟩ := exists_root_of_degree_eq_one
      (show q.degree=1 by rw [degree_eq_natDegree hq0,hn]; rfl)
    have hroot : F.IsRoot r := hr.dvd hq
    exact no_linear_root A B r (by simpa [F,IsRoot] using hroot)
  refine ⟨fun h => ?_,?_⟩
  · have hh := natDegree_eq_zero_of_isUnit h
    omega
  · intro f g heq
    have hnfg : f*g≠0 := by simpa [←heq] using hF
    have hfn := left_ne_zero_of_mul hnfg
    have hgn := right_ne_zero_of_mul hnfg
    have hs := hd
    rw [heq, natDegree_mul hfn hgn] at hs
    by_cases h0 : f.natDegree=0
    · left
      apply isUnit_iff_degree_eq_zero.mpr
      rw [degree_eq_natDegree hfn,h0]
      rfl
    by_cases h1 : g.natDegree=0
    · right
      apply isUnit_iff_degree_eq_zero.mpr
      rw [degree_eq_natDegree hgn,h1]
      rfl
    exfalso
    have hf1 : f.natDegree≠1 := no_one_factor ⟨g,heq⟩
    have hg1 : g.natDegree≠1 := no_one_factor ⟨f,heq.trans (mul_comm _ _)⟩
    exact common_split_obstruction hK hE hA hplus hminus
      (normalize_quadratics hA (by omega) (by omega) heq)

example :
    (∀ X u v s n : ℚ, u^2=X → v^2=X-36 → s^2=X+37 →
      n^2=(X-78)^2+864 → ∃ a b : ℚ, a^2-6*b^2=X-78 ∧ 2*a*b=12) →
    (∀ X r j : ℚ, r^2-6*j^2=(X-36)*(X+37)*(X-78) →
      2*r*j=12*(X-36)*(X+37) → X=36 ∨ X=(-37)) →
    ∀ A B : ℚ, A≠0 → quadraticSplit A (B+6) 73 → quadraticSplit A (B-6) 73 →
      Irreducible ((C A*X^2+C B)^2-C 193 : ℚ[X]) :=
  fun hK hE _ _ hA hp hm => irreducible_of_outside_splits hK hE hA hp hm

#print axioms irreducible_of_outside_splits
end Erdos396.QuarticFour.Discriminant193
