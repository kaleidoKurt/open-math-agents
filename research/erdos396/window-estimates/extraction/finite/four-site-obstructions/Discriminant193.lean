import RationalObstruction

/-! Rational and irrational coefficients below use the basis 1, w of
Q(sqrt(-6)), where w²=-6. The two explicit inputs are proved by the separate
number field descent and Cassels pairing calculation. -/
namespace Erdos396.QuarticFour.Discriminant193
open Erdos396.QuarticFour.RationalObstruction

/-- The element X-78+12w is a square in the quadratic field under the four
square conditions. Its square root has coordinates a and b. -/
def squareclassInput : Prop := ∀ X u v s n : ℚ,
  u^2=X → v^2=X-36 → s^2=X+37 → n^2=(X-78)^2+864 →
  ∃ a b : ℚ, a^2-6*b^2=X-78 ∧ 2*a*b=12

/-- Projection of E(Q(sqrt(-6))) = E[2] to its affine rational first coordinates.
The equations are the two coefficients of the Weierstrass equation for y=r+jw. -/
def ellipticInput : Prop := ∀ X r j : ℚ,
  r^2-6*j^2=(X-36)*(X+37)*(X-78) →
  2*r*j=12*(X-36)*(X+37) → X=36 ∨ X=(-37)

theorem forbidden_four_squares (hK : squareclassInput) (hE : ellipticInput)
    {X u v s n : ℚ} (hX : 36<X) (hu : u^2=X) (hv : v^2=X-36)
    (hs : s^2=X+37) (hn : n^2=(X-78)^2+864) : False := by
  obtain ⟨a,b,ha,hb⟩ := hK X u v s n hu hv hs hn
  have hpoint := hE X (v*s*a) (v*s*b) (by
    rw [←hv,←hs]
    linear_combination (v*s)^2*ha) (by
    rw [←hv,←hs]
    linear_combination (v*s)^2*hb)
  rcases hpoint with h | h <;> linarith

private theorem no_square_from_hyperbolas (hK : squareclassInput)
    (hE : ellipticInput) {P Q S T B z : ℚ}
    (hP : P^2=Q^2+1) (hS : S^2=T^2+73)
    (hB : B=P*S) (hT : Q*T=6) (hz : z^2=B^2-193) : False := by
  have hT0 : T≠0 := by intro hh; rw [hh] at hT; norm_num at hT
  have hTT : Q^2*T^2=36 := by rw [←mul_pow,hT]; norm_num
  have hu : (P*T)^2=36+T^2 := by
    rw [mul_pow,hP]
    linarith only [hTT]
  apply forbidden_four_squares hK hE (X:=36+T^2) (u:=P*T) (v:=T) (s:=S) (n:=T*z)
    (by nlinarith only [sq_pos_of_ne_zero hT0]) hu (by ring) (by linarith only [hS])
  rw [mul_pow,hz,hB,mul_pow]
  linear_combination S^2*hu + (36+T^2)*hS

theorem no_third_square (hK : squareclassInput) (hE : ellipticInput)
    (A B h k c d z : ℚ) (hA : A≠0)
    (hc : c^2=(B+6)^2-73) (hd : d^2=(B-6)^2-73)
    (hh : h^2=2*A*(c-(B+6))) (hk : k^2=2*A*(d-(B-6))) :
    z^2≠B^2-193 := by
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
  apply no_square_from_hyperbolas hK hE (P:=P) (Q:=Q) (S:=S) (T:=T) (B:=B) (z:=z) _ _ _ _ hz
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


theorem common_split_no_square (hK : squareclassInput) (hE : ellipticInput)
    {A B : ℚ} (hA : A≠0) (hplus : quadraticSplit A (B+6) 73)
    (hminus : quadraticSplit A (B-6) 73) : ¬IsSquare (B^2-193) := by
  have h73 : ¬IsSquare (73 : ℚ) := by norm_num
  obtain ⟨h,c,hc,hh⟩ := split_normal_form hA h73 hplus
  obtain ⟨k,d,hd,hk⟩ := split_normal_form hA h73 hminus
  rintro ⟨z,hz⟩
  exact no_third_square hK hE A B h k c d z hA hc hd hh hk (by nlinarith only [hz])

theorem common_split_obstruction (hK : squareclassInput) (hE : ellipticInput)
    {A B : ℚ} (hA : A≠0) (hplus : quadraticSplit A (B+6) 73)
    (hminus : quadraticSplit A (B-6) 73) : ¬quadraticSplit A B 193 := by
  intro hf
  have h193 : ¬IsSquare (193 : ℚ) := by norm_num
  obtain ⟨_,z,hz,_⟩ := split_normal_form hA h193 hf
  exact common_split_no_square hK hE hA hplus hminus ⟨z,by nlinarith only [hz]⟩

theorem no_linear_root (A B t : ℚ) : (A*t^2+B)^2-193 ≠ 0 := by
  intro h
  have hn : ¬IsSquare (193:ℚ) := by norm_num
  exact hn ⟨A*t^2+B,by nlinarith only [h]⟩

#print axioms forbidden_four_squares
#print axioms common_split_no_square
#print axioms common_split_obstruction
#print axioms no_linear_root
end Erdos396.QuarticFour.Discriminant193
