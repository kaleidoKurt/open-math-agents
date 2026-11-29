import Discriminant193

namespace Erdos396.QuarticFour.OutsideConstants
open Polynomial
open Erdos396.QuarticFour.RationalObstruction

/-- If the product of two natural numbers is a prime times a square, and their
sum is coprime to the square root, one of the two numbers is a square. -/
theorem square_root_choice {p u v h : ℕ} (hp : p.Prime)
    (hprod : u*v=p*h^2) (hcop : (u+v).Coprime h) : IsSquare u ∨ IsSquare v := by
  have choose (u v : ℕ) (he : u*v=p*h^2) (hc : (u+v).Coprime h)
      (hu : p∣u) : IsSquare v := by
    obtain ⟨j,rfl⟩ := hu
    have hj : j*v=h^2 := by nlinarith only [he,hp.pos]
    have hrel : v.Coprime j := by
      by_contra hbad
      obtain ⟨q,hq,hqv,hqj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
      have hqp : q ∣ h := hq.dvd_of_dvd_pow (hj ▸ dvd_mul_of_dvd_right hqv j)
      exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨q,hq,dvd_add (dvd_mul_of_dvd_right hqj p) hqv,hqp⟩) hc
    have hunit : IsUnit (gcd v j) := by
      change IsUnit (v.gcd j)
      rw [hrel.gcd_eq_one]
      exact isUnit_one
    obtain ⟨b,hb⟩ := exists_eq_pow_of_mul_eq_pow hunit ((mul_comm v j).trans hj)
    exact ⟨b,by simpa [pow_two] using hb⟩
  have hdiv : p∣u*v := hprod ▸ dvd_mul_right _ _
  rcases hp.dvd_mul.mp hdiv with h | h
  · exact Or.inr (choose u v hprod hcop h)
  · exact Or.inl (choose v u (by simpa [mul_comm] using hprod)
      (by simpa [add_comm] using hcop) h)

private theorem integral_roots {s N : ℕ} {U V : ℚ}
    (hsum : U+V=s) (hprod : U*V=N) (hU : 0≤U) (hV : 0≤V) :
    ∃ u v : ℕ, (u:ℚ)=U ∧ (v:ℚ)=V := by
  have integer (U V : ℚ) (hu : 0≤U) (hs : U+V=s) (hp : U*V=N) : ∃ n : ℕ,(n:ℚ)=U := by
    have hi : IsIntegral ℤ U := by
      use X^2+(C (-(s:ℤ))*X+C (N:ℤ))
      constructor
      · apply monic_X_pow_add
        compute_degree
        norm_num
      · simp
        linear_combination U*hs-hp
    obtain ⟨z,hz⟩ := (isIntegrallyClosed_iff ℚ).mp (inferInstance : IsIntegrallyClosed ℤ) hi
    change (z:ℚ)=U at hz
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0≤z by exact_mod_cast hz ▸ hu)
    exact ⟨n,by simpa using hz⟩
  obtain ⟨u,hu⟩ := integer U V hU hsum hprod
  obtain ⟨v,hv⟩ := integer V U hV (by rwa [add_comm]) (by rwa [mul_comm])
  exact ⟨u,v,hu,hv⟩

/-- A single positive row can be normalized with the common coefficient
-1/(2h), where h is its reduced denominator after doubling. -/
private theorem positive_row {h s : ℕ} {C z : ℚ} (hh : h≠0)
    (hC : 0<C) (hz : z^2=C^2-73) (hs : 2*C*h=s) (hc : s.Coprime h) :
    ∃ l c : ℚ, c^2=C^2-73 ∧ l^2=2*(-1/(2*h))*(c-C) := by
  have hh' : (0:ℚ)<h := by exact_mod_cast Nat.pos_of_ne_zero hh
  let U := (C+z)*h
  let V := (C-z)*h
  have hsum : U+V=s := by dsimp [U,V]; linarith only [hs]
  have hp : U*V=73*(h:ℚ)^2 := by
    dsimp [U,V]
    linear_combination -(h:ℚ)^2*hz
  have c1 : 0≤C+z := by nlinarith [sq_nonneg (C+z),sq_nonneg (C-z)]
  have c2 : 0≤C-z := by nlinarith [sq_nonneg (C+z),sq_nonneg (C-z)]
  obtain ⟨u,v,hu,hv⟩ := integral_roots (N:=73*h^2) hsum (by exact_mod_cast hp)
    (mul_nonneg c1 hh'.le) (mul_nonneg c2 hh'.le)
  have hsv : u+v=s := by exact_mod_cast (show (u:ℚ)+v=s by rwa [hu,hv])
  have hpr : u*v=73*h^2 := by exact_mod_cast (show (u:ℚ)*v=73*(h:ℚ)^2 by rwa [hu,hv])
  have choose (c : ℚ) (w : ℕ) (he : c^2=C^2-73) (hw : (w:ℚ)^2=(C-c)*h) :
       ∃ l c : ℚ, c^2=C^2-73 ∧ l^2=2*(-1/(2*h))*(c-C) := by
    refine ⟨w/h,c,he,?_⟩
    field_simp
    linarith only [hw]
  rcases square_root_choice (by decide : Nat.Prime 73) hpr (hsv ▸ hc) with ⟨w,hw⟩ | ⟨w,hw⟩
  · apply choose (-z) w (by simpa using hz)
    rw [sub_neg_eq_add]
    change (w:ℚ)^2=U
    rw [←hu,hw]
    push_cast
    ring
  · apply choose z w hz
    change (w:ℚ)^2=V
    rw [←hv,hw]
    push_cast
    ring

private def normal (A C : ℚ) := ∃ l c : ℚ, c^2=C^2-73 ∧ l^2=2*A*(c-C)

private theorem reflect_normal {A C : ℚ} (h : normal A C) : normal (-A) (-C) := by
  obtain ⟨l,c,hc,hl⟩ := h
  exact ⟨l,-c,by nlinarith only [hc],by nlinarith only [hl]⟩

private theorem positive_outside {B : ℚ} (hB : 0≤B)
    (hp : IsSquare ((B+6)^2-73)) (hm : IsSquare ((B-6)^2-73)) :
    ∃ A : ℚ, A≠0 ∧ normal A (B+6) ∧ normal A (B-6) := by
  obtain ⟨z,hz⟩ := hm
  obtain ⟨w,hw⟩ := hp
  have hb : 0<B-6 := by nlinarith [sq_nonneg z]
  let R := 2*(B-6)
  let k := R.num.natAbs
  let h := R.den
  have hh : h≠0 := R.den_ne_zero
  have hq : (h:ℚ)≠0 := by exact_mod_cast hh
  have hik : (k:ℤ)=R.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (by dsimp [R]; linarith))
  have hkq : (k:ℚ)=(R.num:ℚ) := by exact_mod_cast hik
  have he : 2*(B-6)*(h:ℚ)=k := by
    rw [hkq]
    exact ((div_eq_iff hq).mp R.num_div_den).symm
  have hc : k.Coprime h := R.reduced
  refine ⟨-1/(2*h),by positivity,?_,?_⟩
  · apply positive_row (s:=k+24*h) (z:=w) hh (by linarith)
      (by nlinarith only [hw]) ?_ (by simpa using hc)
    push_cast
    linarith only [he]
  · exact positive_row (s:=k) (z:=z) hh hb (by nlinarith only [hz]) he hc

private theorem simultaneous_normals {B : ℚ}
    (hp : IsSquare ((B+6)^2-73)) (hm : IsSquare ((B-6)^2-73)) :
    ∃ A : ℚ, A≠0 ∧ normal A (B+6) ∧ normal A (B-6) := by
  by_cases hB : 0≤B
  · exact positive_outside hB hp hm
  have e1 : (-B+6)^2-73=(B-6)^2-73 := by ring
  have e2 : (-B-6)^2-73=(B+6)^2-73 := by ring
  obtain ⟨A,ha,hplus,hminus⟩ := positive_outside (B:=-B) (by linarith)
    (e1.symm ▸ hm) (e2.symm ▸ hp)
  refine ⟨-A,neg_ne_zero.mpr ha,?_,?_⟩
  · simpa only [neg_sub, sub_neg_eq_add,add_comm] using reflect_normal hminus
  · convert reflect_normal hplus using 1
    ring

/-- The two outside constant-term squares already ensure one simultaneous
quadratic split, permitting the substitution to be chosen after B. -/
theorem common_quadratic_of_constant_squares {B : ℚ}
    (hp : IsSquare ((B+6)^2-73)) (hm : IsSquare ((B-6)^2-73)) :
    ∃ A : ℚ, A≠0 ∧ quadraticSplit A (B+6) 73 ∧ quadraticSplit A (B-6) 73 := by
  obtain ⟨A,ha,hp,hm⟩ := simultaneous_normals hp hm
  have split {C : ℚ} (hc : normal A C) : quadraticSplit A C 73 := by
    obtain ⟨l,c,hc,hl⟩ := hc
    refine ⟨l,c,-l,c,fun t => ?_⟩
    linear_combination t^2*hl-hc
  exact ⟨A,ha,split hp,split hm⟩

theorem no_three_constants_97 (hE : finiteCurve) {B : ℚ}
    (hp : IsSquare ((B+6)^2-73)) (hm : IsSquare ((B-6)^2-73)) :
    ¬ IsSquare (B^2-97) := by
  obtain ⟨A,ha,⟨l,c,hc,hl⟩,k,d,hd,hk⟩ := simultaneous_normals hp hm
  rintro ⟨z,hz⟩
  exact no_third_split hE A B l k c d z ha hc hd hl hk (by nlinarith only [hz])

theorem no_three_constants_193 (hK : Discriminant193.squareclassInput)
    (hE : Discriminant193.ellipticInput) {B : ℚ}
    (hp : IsSquare ((B+6)^2-73)) (hm : IsSquare ((B-6)^2-73)) :
    ¬ IsSquare (B^2-193) := by
  obtain ⟨A,ha,hplus,hminus⟩ := common_quadratic_of_constant_squares hp hm
  exact Discriminant193.common_split_no_square hK hE ha hplus hminus

#print axioms square_root_choice
#print axioms common_quadratic_of_constant_squares
#print axioms no_three_constants_97
#print axioms no_three_constants_193
end Erdos396.QuarticFour.OutsideConstants
