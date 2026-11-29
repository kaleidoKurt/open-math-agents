import Cyclo1155

/-! Identify the exact Mathlib Euclidean quotient and its residue. -/
open Polynomial Erdos396.Horner
namespace Erdos396.Top1155
set_option maxRecDepth 65536

private theorem coeffs (s : List ℤ) (i : ℕ) : (ev (X:ℤ[X]) s).coeff i = (s[i]?).getD 0 := by
  induction s generalizing i with
  | nil => simp [ev]
  | cons a s ih =>
    have e : (a:ℤ[X]) = C a := (map_intCast (C:ℤ →+* ℤ[X]) a).symm
    cases i with
    | zero =>
      change ((a:ℤ[X])+X*ev X s).coeff 0 = a
      rw [coeff_add,intCast_coeff_zero,coeff_X_mul_zero,add_zero]
      rfl
    | succ i =>
      change ((a:ℤ[X])+X*ev X s).coeff (i+1) = (s[i]?).getD 0
      rw [coeff_add,e,coeff_C_of_ne_zero (by omega),zero_add,coeff_X_mul,ih]

private theorem degreeV {v : List ℤ} {d : ℕ} {c : ℤ}
    (len : v.length=d+1) (lc : v[d]?.getD 0 = c) (c0 : c ≠ 0) :
    (ev (X:ℤ[X]) v).natDegree=d ∧ (ev (X:ℤ[X]) v).leadingCoeff=c := by
  have lo : (ev (X:ℤ[X]) v).coeff d = c := (coeffs v d).trans lc
  have hi : (ev (X:ℤ[X]) v).natDegree ≤ d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeffs,List.getElem?_eq_none (by omega : v.length≤j)]
    rfl
  have deg := natDegree_eq_of_le_of_coeff_ne_zero hi (by rwa [lo])
  exact ⟨deg,by rwa [← coeff_natDegree,deg]⟩

theorem true_quotient :
    let f := (X:ℤ[X])^1155+1
    let D := (cyclotomic 2310 ℤ)^2
    (f /ₘ D).eval (-1) = 47 ∧
      (f %ₘ D).natDegree = 959 ∧ (f %ₘ D).leadingCoeff = 263 := by
  have hd := degreeV (v:=H) (d:=480) (c:=1) (by decide +kernel) (by decide +kernel) (by decide)
  have hr := degreeV (v:=R) (d:=959) (c:=263) (by decide +kernel) (by decide +kernel) (by decide)
  have ident : ev (X:ℤ[X]) S = (cyclotomic 2310 ℤ)^2 := by
    apply Polynomial.funext
    intro z
    rw [eval_ev,eval_pow,←H_at,squares]
  have ex := expansion (X:ℤ[X])
  rw [ident] at ex
  have hdeg : (ev (X:ℤ[X]) R).degree < ((cyclotomic 2310 ℤ)^2).degree := by
    apply degree_lt_degree
    rw [hr.1,natDegree_pow,←top_row,hd.1]
    decide
  have h := div_modByMonic_unique (f:= (X:ℤ[X])^1155+1) (ev X Q) (ev X R)
    ((cyclotomic.monic 2310 ℤ).pow 2) ⟨by simpa only [mul_comm,add_comm] using ex.symm,hdeg⟩
  dsimp only
  rw [h.1,h.2,eval_ev,phase_value.1,hr.1,hr.2]
  simp

end Erdos396.Top1155
#print axioms Erdos396.Top1155.true_quotient
