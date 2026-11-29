import BalancedRowSupply
import BoxFeasibility

/-! # Leading coefficients of the endpoint and normalized cyclotomic rows -/
namespace Erdos396.CertificateAssembly
open Polynomial Finset Filter CyclotomicSupply

private theorem normalized_lc {F G : ℤ[X]} {s : ℤ} {V b : ℕ} (hV : 0<V)
    (h : F.comp (affine s V) = C (b : ℤ)*G) :
    b*G.leadingCoeff.natAbs=F.leadingCoeff.natAbs*V^F.natDegree := by
  have hv : (V:ℤ) ≠ 0 := by exact_mod_cast hV.ne'
  have hdeg : (affine s V).natDegree ≠ 0 := by rw [affine,natDegree_linear hv]; decide
  have he := congrArg leadingCoeff h.symm
  rw [leadingCoeff_comp hdeg,leadingCoeff_mul,leadingCoeff_C,show (affine s V).leadingCoeff=(V:ℤ) from leadingCoeff_linear hv] at he
  simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] using congrArg Int.natAbs he

theorem endpoint_law {E : ℤ[X]} {M A D s V h : ℕ} (hM : 0<M) (hA : 0<A) (hD : 0<D) (hV : 0<V)
    (hn : ∀ x : ℕ, 0≤E.eval (x:ℤ))
    (he : ∀ x : ℕ, M*(E.eval (x:ℤ)).natAbs=A*(s+V*x)^D+h) :
    E.natDegree=D ∧ M*E.leadingCoeff.natAbs=A*V^D := by
  let P : ℤ[X] := C (A:ℤ)*X^D+C (h:ℤ)
  have ha : (A:ℤ) ≠ 0 := by exact_mod_cast hA.ne'
  have hdeg : P.natDegree=D := by
    change (C (A:ℤ)*X^D+C (h:ℤ)).natDegree=D
    rw [natDegree_add_C,natDegree_C_mul_X_pow _ _ ha]
  have hl : P.leadingCoeff=A := by
    dsimp [P]
    rw [add_comm,leadingCoeff_add_of_degree_lt,leadingCoeff_C_mul_X_pow]
    apply lt_of_le_of_lt degree_C_le
    rw [degree_C_mul_X_pow D ha]
    exact_mod_cast hD
  have ident : P.comp (affine s V) = C (M:ℤ)*E := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=ℤ))).mono
    rintro _ ⟨x,rfl⟩
    have hx := congrArg (fun z : ℕ => (z:ℤ)) (he x)
    push_cast at hx
    rw [abs_of_nonneg (hn x)] at hx
    change (P.comp (affine s V)).eval (x:ℤ)=(C (M:ℤ)*E).eval (x:ℤ)
    simpa [P,eval_affine,add_comm (s:ℤ)] using hx.symm
  exact ⟨(natDegree_normalized hV hM ident).trans hdeg,by simpa [hdeg,hl] using normalized_lc hV ident⟩

theorem row_law {L : ℕ} (g B : Fin L → ℕ) (r : Row g) {G : ℤ[X]} {V b : ℕ} {s : ℤ}
    (hg : ∀ i, 0<g i) (hB : 0<B r.1) (hV : 0<V) (hb : 0<b)
    (h : (rowPoly g B r).comp (affine s V)=C (b:ℤ)*G) :
    G.natDegree=(2*r.2.val).totient*otherProduct g r.1 ∧
    b*G.leadingCoeff.natAbs=(B r.1)^(2*r.2.val).totient*V^G.natDegree := by
  have hbz : (B r.1:ℤ) ≠ 0 := by exact_mod_cast hB.ne'
  have hm : 0<otherProduct g r.1 := Finset.prod_pos fun i _ => hg i
  have deg : (C (B r.1:ℤ)*X^(otherProduct g r.1)).natDegree=otherProduct g r.1 :=
    natDegree_C_mul_X_pow _ _ hbz
  have de : G.natDegree=(rowPoly g B r).natDegree := natDegree_normalized hV hb h
  have raw : (rowPoly g B r).leadingCoeff=(B r.1:ℤ)^(2*r.2.val).totient := by
    unfold rowPoly
    rw [leadingCoeff_comp (show (C (B r.1:ℤ)*X^(otherProduct g r.1)).natDegree≠0 by rw [deg]; exact hm.ne'),(cyclotomic.monic _ ℤ).leadingCoeff,
      leadingCoeff_C_mul_X_pow,natDegree_cyclotomic,one_mul]
  exact ⟨by rw [de,rowPoly,natDegree_comp,deg,natDegree_cyclotomic],by simpa [de,raw] using normalized_lc hV h⟩

theorem strict_coefficient {α β e D M a B b k m V g : ℕ}
    (he : 0<e) (hV : 0<V) (hB : 0<B) (hb : 0<b) (hle : M<a)
    (heq : e=k*m) (hD : D=g*m) (hα : M*α=(a*B^g)*V^D)
    (hβ : b*β=B^k*V^e) : β^D<α^e := by
  have hmask : β^D ≤ (b*β)^D := Nat.pow_le_pow_left (by nlinarith only [hb]) _
  have heqpow : k*D=g*e := by rw [hD,heq]; ring
  have h1 : M^e*(b*β)^D = M^e*(B^(g*e)*V^(D*e)) := by
    rw [hβ,mul_pow,←pow_mul,←pow_mul,heqpow,Nat.mul_comm e D]
  have h2 : (M*α)^e = a^e*(B^(g*e)*V^(D*e)) := by rw [hα,mul_pow,mul_pow,←pow_mul,←pow_mul]; ring
  have hlt := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hle he.ne')
    (Nat.mul_pos (pow_pos hB (g*e)) (pow_pos hV (D*e)))
  rw [←h1,←h2,mul_pow M α] at hlt
  exact lt_of_not_ge (fun hcontra => (Nat.not_lt_of_ge (Nat.mul_le_mul_left (M^e) (hcontra.trans hmask))) hlt)

end Erdos396.CertificateAssembly
