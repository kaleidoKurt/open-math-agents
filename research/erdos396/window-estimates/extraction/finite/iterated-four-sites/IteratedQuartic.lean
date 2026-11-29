import Mathlib

/-! A square value of an irreducible symmetric quartic at a nonzero rational
point yields an explicit quadratic substitution into two reflected quartics. -/
noncomputable section
namespace Erdos396.IteratedQuartic
open Polynomial

def source (A B d : ℚ) : ℚ[X] := (C A*X^2+C B)^2-C d

def scale (h z d : ℚ) : ℚ := 2*h*(z^2-d)

def shift (A B d h z : ℚ) : ℚ := 2*z*(A^2*h^4-B^2+d)/A

def factorValue (d h z m u : ℚ) : ℚ :=
  (u^2-2*h*z*u+(2*h^2*(z^2+d)-m))^2-d*(2*h*u-4*h^2*z)^2

def factor (d h z m : ℚ) : ℚ[X] :=
  (X^2+(C (-2*h*z)*X+C (2*h^2*(z^2+d)-m)))^2-
    C d*(C (2*h)*X+C (-4*h^2*z))^2

def substitute (l m : ℚ) : ℚ[X] := C l⁻¹*(X^2-C m)

theorem factor_eval (d h z m u : ℚ) :
    (factor d h z m).eval u = factorValue d h z m u := by
  simp [factor,factorValue]
  ring

set_option maxHeartbeats 1200000 in
/-- A denominator-cleared identity with no division by the scale. -/
theorem identity_cleared {A B d h z : ℚ} (hA : A≠0)
    (hz : z^2+d=2*z*(A*h^2+B)) (u : ℚ) :
    (A*(u^2-shift A B d h z)^2+B*(scale h z d)^2)^2-d*(scale h z d)^4 =
    A^2*factorValue d h z (shift A B d h z) u*factorValue d h z (shift A B d h z) (-u) := by
  have hd : d=2*z*(A*h^2+B)-z^2 := by linarith only [hz]
  subst d
  dsimp [scale,shift,factorValue]
  field_simp
  ring

theorem iterated_factorization {A B d h z : ℚ} (hA : A≠0)
    (hz : z^2+d=2*z*(A*h^2+B)) (hl : scale h z d≠0) :
    let l := scale h z d
    let m := shift A B d h z
    let q := factor d h z m
    (source A B d).comp (substitute l m)=C (A^2/l^4)*(q*q.comp (-X)) := by
  dsimp only
  apply Polynomial.funext
  intro u
  simp only [eval_comp,source,substitute,eval_sub,eval_pow,eval_add,eval_mul,eval_C,eval_X,
    eval_neg,factor_eval]
  have hh := identity_cleared hA hz u
  field_simp
  linear_combination hh

theorem factor_quartic (d h z m : ℚ) : (factor d h z m).IsMonicOfDegree 4 := by
  unfold factor
  apply (isMonicOfDegree_iff _ _).mpr
  constructor <;> compute_degree <;> norm_num

theorem factor_distinct {d h z m : ℚ} (hh : h≠0) (hz : z≠0) :
    factor d h z m ≠ (factor d h z m).comp (-X) := by
  intro he
  have hv (u : ℚ) : factorValue d h z m u = factorValue d h z m (-u) := by
    have hh' := congrArg (eval u) he
    simpa [eval_comp,factor_eval] using hh'
  have h1 := hv 1
  have h2 := hv 2
  dsimp [factorValue] at h1 h2
  have hzero : h*z=0 := by linear_combination (2*h1-h2)/48
  exact (mul_ne_zero hh hz) hzero

/-- Choosing z from a rational square value. This is also the precise validity
check on the scale when no irreducibility hypothesis is used. -/
theorem square_value_data {A B d h y : ℚ} (hd : d≠0) (hh : h≠0) (hy : y≠0)
    (hval : y^2=(A*h^2+B)^2-d) :
    let z := A*h^2+B+y
    z≠0 ∧ z^2+d=2*z*(A*h^2+B) ∧ scale h z d≠0 := by
  dsimp only
  have hnorm : (A*h^2+B+y)*(A*h^2+B-y)=d := by linear_combination -hval
  have hz : A*h^2+B+y≠0 := by intro he; rw [he,zero_mul] at hnorm; exact hd hnorm.symm
  have hid : (A*h^2+B+y)^2-d=2*y*(A*h^2+B+y) := by linear_combination -hval
  refine ⟨hz,by linear_combination hval,?_⟩
  unfold scale
  rw [hid]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hh) (mul_ne_zero (mul_ne_zero (by norm_num) hy) hz)

/-- If the original symmetric quartic is irreducible, every nonzero rational
site with square value yields two distinct genuine monic quartics. -/
theorem of_irreducible_square_value {A B d h y : ℚ} (hA : A≠0)
    (hi : Irreducible (source A B d)) (hh : h≠0) (hval : y^2=(A*h^2+B)^2-d) :
    let z := A*h^2+B+y
    let l := scale h z d
    let m := shift A B d h z
    let q := factor d h z m
    l≠0 ∧ q.IsMonicOfDegree 4 ∧ q≠q.comp (-X) ∧
      (source A B d).comp (substitute l m)=C (A^2/l^4)*(q*q.comp (-X)) := by
  have h2 : (C A*X^2+C B).natDegree=2 := by simp [natDegree_C_mul_X_pow _ _ hA]
  have hD : (source A B d).natDegree=4 := by simp [source,natDegree_pow,h2]
  have hd : d≠0 := by
    rintro rfl
    have he : source A B 0=(C A*X^2+C B)*(C A*X^2+C B) := by simp [source,pow_two]
    have hu : IsUnit (C A*X^2+C B) := or_self_iff.mp (hi.isUnit_or_isUnit he)
    have hu0 := natDegree_eq_zero_of_isUnit hu
    omega
  have hy : y≠0 := by
    rintro rfl
    have hr : (source A B d).IsRoot h := by
      simpa [source,IsRoot] using hval.symm
    have h1 : (source A B d).natDegree=1 := natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root hi hr)
    exact (by decide : (4:ℕ)≠1) (hD.symm.trans h1)
  obtain ⟨hz,he,hl⟩ := square_value_data hd hh hy hval
  exact ⟨hl,factor_quartic _ _ _ _,factor_distinct hh hz,iterated_factorization hA he hl⟩

#print axioms identity_cleared
#print axioms of_irreducible_square_value
end Erdos396.IteratedQuartic
