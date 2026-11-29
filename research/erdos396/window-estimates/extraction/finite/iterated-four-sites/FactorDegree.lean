import IteratedQuartic

namespace Erdos396.IteratedQuartic
noncomputable section
open Polynomial

/-- Every nonconstant divisor of a composition with an irreducible outer
polynomial has degree at least the degree of that outer polynomial. -/
theorem le_degree_of_composition_divisor {F S g : ℚ[X]} (hF : Irreducible F)
    (hg : 0<g.natDegree) (hd : g ∣ F.comp S) : F.natDegree≤g.natDegree := by
  have hg0 : g≠0 := by intro he; simp [he] at hg
  let : Nontrivial (AdjoinRoot g) := AdjoinRoot.nontrivial g
    (ne_of_gt (natDegree_pos_iff_degree_pos.mp hg))
  let : Module.Finite ℚ (AdjoinRoot g) := (AdjoinRoot.powerBasis hg0).finite
  let b := Polynomial.aeval (AdjoinRoot.root g) S
  have hroot : Polynomial.aeval b F=0 := by
    change Polynomial.aeval (Polynomial.aeval (AdjoinRoot.root g) S) F=0
    rw [← Polynomial.aeval_comp, AdjoinRoot.aeval_eq]
    exact AdjoinRoot.mk_eq_zero.mpr hd
  have hm := minpoly.eq_of_irreducible hF hroot
  have hlim := minpoly.natDegree_le (A:=ℚ) b
  rw [← hm, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hF.ne_zero))] at hlim
  exact hlim.trans_eq (finrank_quotient_span_eq_natDegree (f:=g))

theorem irreducible_of_same_degree_divisor {F S g : ℚ[X]} (hF : Irreducible F)
    (hd : g∣F.comp S) (hg : g.natDegree=F.natDegree) (hpos : 0<g.natDegree) :
    Irreducible g := by
  have hg0 : g≠0 := by intro he; simp [he] at hpos
  refine ⟨fun hu => ?_,?_⟩
  · have := natDegree_eq_zero_of_isUnit hu
    omega
  · intro u v huv
    have hmul : u*v≠0 := huv ▸ hg0
    have hu := left_ne_zero_of_mul hmul
    have hv := right_ne_zero_of_mul hmul
    by_cases h : 0<u.natDegree
    · have hdiv : u∣g := ⟨v,huv⟩
      have he := le_degree_of_composition_divisor hF h (hdiv.trans hd)
      rw [← hg] at he
      rw [huv,natDegree_mul hu hv] at he
      right
      apply isUnit_iff_degree_eq_zero.mpr
      rw [degree_eq_natDegree hv,show v.natDegree=0 by omega]
      rfl
    · left
      apply isUnit_iff_degree_eq_zero.mpr
      rw [degree_eq_natDegree hu,show u.natDegree=0 by omega]
      rfl

/-- The reflected components in the explicit factorization are irreducible
quartics over ℚ when the original quartic is irreducible. -/
theorem factors_irreducible {A B d h y : ℚ} (hA : A≠0)
    (hi : Irreducible (source A B d)) (hh : h≠0) (hval : y^2=(A*h^2+B)^2-d) :
    let z:=A*h^2+B+y
    let q:=factor d h z (shift A B d h z)
    Irreducible q ∧ Irreducible (q.comp (-X)) := by
  let z:=A*h^2+B+y
  let l:=scale h z d
  let m:=shift A B d h z
  let q:=factor d h z m
  have hterm := of_irreducible_square_value hA hi hh hval
  change l≠0 ∧ q.IsMonicOfDegree 4 ∧ q≠q.comp (-X) ∧ _ at hterm
  obtain ⟨_,hdeg,_,heq⟩ := hterm
  change (source A B d).comp (substitute l m)=C (A^2/l^4)*(q*q.comp (-X)) at heq
  have h4 : (source A B d).natDegree=4 := by simp [source,natDegree_pow,natDegree_C_mul_X_pow _ _ hA]
  have hq := hdeg.natDegree_eq
  have hr : (q.comp (-X)).natDegree=4 := by simp [natDegree_comp,hq]
  change Irreducible q ∧ Irreducible (q.comp (-X))
  constructor
  · apply irreducible_of_same_degree_divisor (S:=substitute l m) hi _ (hq.trans h4.symm) (by omega)
    rw [heq]
    exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
  · apply irreducible_of_same_degree_divisor (S:=substitute l m) hi _ (hr.trans h4.symm) (by omega)
    rw [heq]
    exact dvd_mul_of_dvd_right (dvd_mul_left ..) _

#print axioms factors_irreducible
end
end Erdos396.IteratedQuartic
