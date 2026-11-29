import Mathlib

/-! A common splitting of the two translates at +6 and -6 prevents a further
quadratic splitting at discriminant 97, conditional on the indicated finite
description of the rational points of one explicit elliptic curve. -/
namespace Erdos396.QuarticFour.RationalObstruction

def finiteCurve : Prop := ∀ X Y : ℚ, Y^2 = X^3 + 30*X^2 - 648*X → X=0

theorem quartic_obstructed (hE : finiteCurve) (x v : ℚ)
    (h : v^2=9*x^4-60*x^2+388) : False := by
  let X := 3*x
  let Y := 3*v
  let W := (Y + X^2-30)/2
  have he : W*X^2 = W^2+30*W-648 := by
    dsimp [W,X,Y]
    nlinarith only [h]
  have hp : (W*X)^2 = W^3+30*W^2-648*W := by
    linear_combination W*he
  have hw := hE _ _ hp
  rw [hw] at he
  norm_num at he

private theorem no_third_from_hyperbolas (hE : finiteCurve) {P Q S T B z : ℚ}
    (hP : P^2=Q^2+1) (hS : S^2=T^2+73)
    (hB : B=P*S) (hT : Q*T=6) (hz : z^2=B^2-97) : False := by
  have hQ : Q≠0 := by intro hh; rw [hh] at hT; norm_num at hT
  have hTT : Q^2*T^2=36 := by rw [←mul_pow,hT]; norm_num
  have hZ : z^2*Q^2 = 73*Q^4 + 12*Q^2+36 := by
    rw [hz,hB,mul_pow,hP,hS]
    linear_combination (Q^2+1)*hTT
  apply quartic_obstructed hE (2*P/Q) (2*z/Q)
  field_simp
  rw [hP]
  linear_combination 4*hZ

/-- The standard coefficient form for simultaneous splitting of
((A*t^2+B±6)^2-73) into two rational quadratics. A splitting of
((A*t^2+B)^2-97) would force B^2-97 to be a rational square. -/
theorem no_third_split (hE : finiteCurve) (A B h k c d z : ℚ) (hA : A≠0)
    (hc : c^2=(B+6)^2-73) (hd : d^2=(B-6)^2-73)
    (hh : h^2=2*A*(c-(B+6))) (hk : k^2=2*A*(d-(B-6))) :
    z^2≠B^2-97 := by
  intro hz
  let U := B+6-c
  let V := B-6-d
  have hu : U*(B+6+c)=73 := by dsimp [U]; nlinarith only [hc]
  have hv : V*(B-6+d)=73 := by dsimp [V]; nlinarith only [hd]
  have hhu : h^2 = -2*A*U := by dsimp [U]; linarith only [hh]
  have hkv : k^2 = -2*A*V := by dsimp [V]; linarith only [hk]
  have hU : U≠0 := by intro z; rw [z] at hu; norm_num at hu
  have hV : V≠0 := by intro z; rw [z] at hv; norm_num at hv
  let w := h*k/(2*A)
  have hw : w^2=U*V := by dsimp [w]; rw [div_pow,mul_pow,hhu,hkv]; field_simp
  have hw0 : w≠0 := by intro z; rw [z] at hw; simp [hU,hV] at hw
  have hab : 4*B*(U*V)=(U+V)*(U*V+73) := by
    linear_combination V*hu+U*hv
  have hsub : 24*(U*V)=(U-V)*(U*V-73) := by
    linear_combination V*hu-U*hv
  let P := (U+V)/(2*w)
  let Q := (U-V)/(2*w)
  let S := (w^2+73)/(2*w)
  let T := (w^2-73)/(2*w)
  apply no_third_from_hyperbolas hE (P:=P) (Q:=Q) (S:=S) (T:=T) (B:=B) (z:=z) _ _ _ _ hz
  · dsimp [P,Q]
    field_simp
    linear_combination -4*hw
  · dsimp [S,T]
    field_simp
    ring
  · dsimp [P,S]
    field_simp
    rw [hw]
    linarith only [hab]
  · dsimp [Q,T]
    field_simp
    rw [hw]
    linarith only [hsub]

/-- Arbitrary rational quadratic factors can be scaled to both have leading
coefficient A. This definition makes no symmetry assumption about the factors. -/
def quadraticSplit (A B D : ℚ) : Prop :=
  ∃ h c k d : ℚ, ∀ t : ℚ, (A*t^2+B)^2-D =
    (A*t^2+h*t+c)*(A*t^2+k*t+d)

private theorem split_normal_form {A B D : ℚ} (hA : A≠0) (hD : ¬IsSquare D)
    (hs : quadraticSplit A B D) :
    ∃ h c : ℚ, c^2=B^2-D ∧ h^2=2*A*(c-B) := by
  obtain ⟨h,c,k,d,F⟩ := hs
  have F0 := F 0
  have F1 := F 1
  have Fm1 := F (-1)
  have F2 := F 2
  have Fm2 := F (-2)
  have hhk : A*(h+k)=0 := by
    linear_combination (F1-Fm1)/6-(F2-Fm2)/12
  have hk : k = -h := by rcases mul_eq_zero.mp hhk with hh | hh; contradiction; linarith
  subst k
  have hcd : h*(c-d)=0 := by linear_combination (F1-Fm1)/2
  have hh2 : 2*A*B=A*(c+d)-h^2 := by linear_combination (F1+Fm1)/2-F0
  have h0 : c*d=B^2-D := by linear_combination -F0
  rcases mul_eq_zero.mp hcd with hh | hdiff
  · have hech : A*(2*B-c-d)=0 := by rw [hh] at hh2; linarith only [hh2]
    rcases mul_eq_zero.mp hech with ha | ht
    · contradiction
    · exfalso
      apply hD
      refine ⟨c-B,?_⟩
      linear_combination h0+c*ht
  · have : d=c := by linarith
    subst d
    refine ⟨h,c,?_,?_⟩
    · linear_combination h0
    · linear_combination hh2

theorem common_split_obstruction (hE : finiteCurve) {A B : ℚ} (hA : A≠0)
    (hplus : quadraticSplit A (B+6) 73)
    (hminus : quadraticSplit A (B-6) 73) :
    ¬quadraticSplit A B 97 := by
  have h73 : ¬IsSquare (73 : ℚ) := by norm_num
  have h97 : ¬IsSquare (97 : ℚ) := by norm_num
  obtain ⟨h,c,hc,hh⟩ := split_normal_form hA h73 hplus
  obtain ⟨k,d,hd,hk⟩ := split_normal_form hA h73 hminus
  intro hbad
  obtain ⟨_,z,hz,_⟩ := split_normal_form hA h97 hbad
  exact no_third_split hE A B h k c d z hA hc hd hh hk hz

theorem no_linear_root (A B t : ℚ) : (A*t^2+B)^2-97 ≠ 0 := by
  intro h
  have hn : ¬IsSquare (97:ℚ) := by norm_num
  exact hn ⟨A*t^2+B,by nlinarith only [h]⟩

end Erdos396.QuarticFour.RationalObstruction
#print axioms Erdos396.QuarticFour.RationalObstruction.no_third_split

#print axioms Erdos396.QuarticFour.RationalObstruction.common_split_obstruction
example :
    (∀ X Y : ℚ, Y^2=X^3+30*X^2-648*X → X=0) →
    ∀ A B : ℚ, A≠0 →
    Erdos396.QuarticFour.RationalObstruction.quadraticSplit A (B+6) 73 →
    Erdos396.QuarticFour.RationalObstruction.quadraticSplit A (B-6) 73 →
    ¬ Erdos396.QuarticFour.RationalObstruction.quadraticSplit A B 97 :=
  fun hE _ _ hA => Erdos396.QuarticFour.RationalObstruction.common_split_obstruction hE hA
#print axioms Erdos396.QuarticFour.RationalObstruction.no_linear_root
