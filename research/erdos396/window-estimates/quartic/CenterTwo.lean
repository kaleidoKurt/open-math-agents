import Mathlib

/-! Algebraic reductions for the four-site family centered at 2. The explicit
rational point descriptions required below are proved separately by descent. -/

namespace Erdos396.CenterTwo

def parameter (t : ℚ) : ℚ := (73*t^2-637)/60

theorem split_plus (t : ℚ) :
    3600*((parameter t+2)^2-73) =
      (73*t^2+292*t+67)*(73*t^2-292*t+67) := by
  unfold parameter
  ring

theorem split_minus (t : ℚ) :
    3600*((parameter t-2)^2-73) =
      (73*t^2+438*t+557)*(73*t^2-438*t+557) := by
  unfold parameter
  ring

theorem even_quotient {b d u v z : ℚ}
    (hu : u^2=(b+2)^2-73) (hv : v^2=(b-2)^2-73) (hz : z^2=b^2-d) :
    (u*v*z/8)^2 = ((b^2-d)/4)^3 + (2*d-154)/4*((b^2-d)/4)^2 +
      ((d-77)^2-1168)/16*((b^2-d)/4) := by
  rw [div_pow, mul_pow, mul_pow, hu, hv, hz]
  ring

def onlyZero (a b : ℚ) : Prop := ∀ x y : ℚ, y^2=x^3+a*x^2+b*x → x=0

private theorem no_even_point {b d u v z : ℚ}
    (hE : onlyZero ((2*d-154)/4) (((d-77)^2-1168)/16)) (hd : ¬IsSquare d)
    (hu : u^2=(b+2)^2-73) (hv : v^2=(b-2)^2-73) (hz : z^2=b^2-d) : False := by
  have h := hE _ _ (even_quotient hu hv hz)
  apply hd
  exact ⟨b, by nlinarith only [h]⟩

theorem rule_out_57 (hE : onlyZero (-10) (-48)) {b u v z : ℚ}
    (hu : u^2=(b+2)^2-73) (hv : v^2=(b-2)^2-73) (hz : z^2=b^2-57) : False := by
  apply no_even_point _ (by norm_num) hu hv hz
  norm_num
  exact hE

theorem rule_out_97 (hE : onlyZero 10 (-48)) {b u v z : ℚ}
    (hu : u^2=(b+2)^2-73) (hv : v^2=(b-2)^2-73) (hz : z^2=b^2-97) : False := by
  apply no_even_point _ (by norm_num) hu hv hz
  norm_num
  exact hE

/-- The rational coordinates on the curve of rank zero are 0 and 73. -/
theorem rule_out_adjacent_73
    (hE : ∀ x y : ℚ, y^2=x^3-142*x^2+5329*x → x=0 ∨ x=73) {b u v : ℚ}
    (hu : u^2=b^2-73) (hv : v^2=(b+2)^2-73) : False := by
  let t := b+u
  let w := b+2+v
  have ht : t^2+73=2*b*t := by dsimp [t]; nlinarith only [hu]
  have hw : w^2+73=2*(b+2)*w := by dsimp [w]; nlinarith only [hv]
  have ht0 : t≠0 := by intro h; rw [h] at ht; norm_num at ht
  have hw0 : w≠0 := by intro h; rw [h] at hw; norm_num at hw
  have hab : (w-t)*(t*w-73)=4*t*w := by linear_combination t*hw-w*ht
  have hwt : w≠t := by
    intro h
    rw [h] at hab
    simp [ht0] at hab
  let x := 73*w/t
  have hd : (w-t-2)^2*t*w=73*(w^2+t^2)-142*t*w := by
    linear_combination (w-t)*hab
  have hh : (w-t-2)^2=73*(w/t)+73*(t/w)-142 := by
    apply (mul_left_cancel₀ (mul_ne_zero ht0 hw0))
    calc
      t*w*(w-t-2)^2=73*(w^2+t^2)-142*t*w := by linear_combination hd
      _=t*w*(73*(w/t)+73*(t/w)-142) := by field_simp [ht0,hw0]
  have hp : (x*(w-t-2))^2=x^3-142*x^2+5329*x := by
    rw [mul_pow,hh]
    dsimp only [x]
    field_simp [ht0,hw0]
    ring
  rcases hE x _ hp with h | h
  · exact (div_ne_zero (mul_ne_zero (by norm_num) hw0) ht0) h
  · apply hwt
    have he := (div_eq_iff ht0).mp h
    linarith only [he]

theorem center_product {b u v : ℚ} (hu : u^2=(b+2)^2-73) (hv : v^2=(b-2)^2-73) :
    let z := (u+v)/2
    let w := (u-v)/2
    z*w=2*b ∧ (z^2-4)*(w^2-4)=292 := by
  dsimp
  constructor
  · linear_combination (hu-hv)/4
  · have h1 : ((u+v)/2)*((u-v)/2)=2*b := by linear_combination (hu-hv)/4
    have h2 : ((u+v)/2)^2+((u-v)/2)^2= b^2-69 := by linear_combination (hu+hv)/2
    calc
      _ = (((u+v)/2)*((u-v)/2))^2 - 4*(((u+v)/2)^2+((u-v)/2)^2)+16 := by ring
      _ = 292 := by rw [h1,h2]; ring

/-- Once v²-4 has square squareclass, this is the map to the genus-two curve. -/
theorem rule_out_105_on_square_side
    (hC : ∀ t y : ℚ, y^2=t*(t-4)*(t+69)*(t^2-36*t+420) →
      t=0 ∨ t=4 ∨ t=(-69)) {b v w z h : ℚ}
    (hvw : v*w=2*b) (hprod : (v^2-4)*(w^2-4)=292)
    (hs : v^2-4=h^2) (hpos : 4<v^2) (hz : z^2=b^2-105) : False := by
  let t := v^2
  have hp : w^2*(t-4)=4*(t+69) := by dsimp [t]; linear_combination hprod
  have hb : b^2*(t-4)=t*(t+69) := by
    have hh : (v*w)^2=(2*b)^2 := congrArg (fun x : ℚ => x^2) hvw
    dsimp [t] at hp ⊢
    linear_combination v^2*hp/4-(v^2-4)*hh/4
  have hf : (t-4)*z^2=t^2-36*t+420 := by
    linear_combination hb+(t-4)*hz
  have hgen : (v*h*(w*h/2)*(h*z))^2 = t*(t-4)*(t+69)*(t^2-36*t+420) := by
    have hw : (w*h/2)^2=t+69 := by
      dsimp [t] at hp ⊢
      linear_combination hp/4-w^2*hs/4
    have hh : (h*z)^2=t^2-36*t+420 := by
      change t-4=h^2 at hs
      linear_combination hf-z^2*hs
    rw [mul_pow, mul_pow, mul_pow, hw, hh, ←hs]
  rcases hC _ _ hgen with h | h | h <;> change v^2=_ at h <;> linarith only [hpos,h]

end Erdos396.CenterTwo

#print axioms Erdos396.CenterTwo.split_plus
#print axioms Erdos396.CenterTwo.split_minus
#print axioms Erdos396.CenterTwo.rule_out_57
#print axioms Erdos396.CenterTwo.rule_out_97
#print axioms Erdos396.CenterTwo.rule_out_adjacent_73
#print axioms Erdos396.CenterTwo.center_product
#print axioms Erdos396.CenterTwo.rule_out_105_on_square_side
