import CubicResidual

/-! The two signed second-digit comparisons in the sextic factorization. -/
namespace SexticPhases

private theorem carry_enclosure {p q j : ℕ} (hp : 0<p)
    (lo : (2*j+1)*p^2 ≤ 2*q) (hi : q < (j+1)*p^2) :
    p^2 ≤ 2*(q%p^2) := by
  have pos := Nat.pow_pos hp (n:=2)
  have lb : j ≤ q/p^2 := (Nat.le_div_iff_mul_le pos).mpr (by
    nlinarith only [lo,Nat.zero_le (p^2)])
  have ub : q/p^2 < j+1 := (Nat.div_lt_iff_lt_mul pos).mpr hi
  have eq : q/p^2 = j := by omega
  have md := Nat.mod_add_div q (p^2)
  rw [eq] at md
  nlinarith only [lo,md]

/-- The upper cubic factor places the square of its cofactor at an integer.
The actual quotient approaches that integer from below. -/
theorem integer_phase {p q u v d k H : ℕ} (hp : 0<p) (hH : 0<H)
    (hd : 0<d) (hu : u=v+d) (hq : H*q=u*v)
    (hb : H*((k+1)*p^2)=u*u) (hs : 2*u*d ≤ H*p^2) :
    p^2 ≤ 2*(q%p^2) := by
  have split : H*((k+1)*p^2) = H*q+u*d := by rw [hq,hb,← Nat.mul_add,← hu]
  have hpos : 0<u*d := Nat.mul_pos (by omega) hd
  apply carry_enclosure (j:=k) hp
  · have h : H*((2*k+1)*p^2) ≤ H*(2*q) := by nlinarith only [split,hs]
    exact le_of_mul_le_mul_left h hH
  · have h : H*q < H*((k+1)*p^2) := by omega
    exact lt_of_mul_lt_mul_left h (Nat.zero_le _)

/-- The lower cubic factor has phase 13/20 or 17/20, with a positive error
strictly less than 3/20. -/
theorem upper_half_phase {p q u v d k r H : ℕ} (hp : 0<p) (hH : 0<H)
    (hu : u=v+d) (hq : H*q=u*v) (hr : r=13 ∨ r=17)
    (hb : 20*(v*v)=(20*k+r)*(H*p^2)) (hs : 20*v*d < 3*(H*p^2)) :
    p^2 ≤ 2*(q%p^2) := by
  have split : 20*(H*q) = (20*k+r)*(H*p^2)+20*v*d := by
    rw [hq,hu,← hb]
    ring
  have hv : 0 ≤ v*d := Nat.zero_le _
  have hP : 0 < H*p^2 := Nat.mul_pos hH (pow_pos hp _)
  apply carry_enclosure (j:=k) hp
  · have h : H*((2*k+1)*p^2) ≤ H*(2*q) := by
      rcases hr with rfl|rfl <;> nlinarith only [split,hv,hP]
    exact le_of_mul_le_mul_left h hH
  · have h : H*q < H*((k+1)*p^2) := by
      rcases hr with rfl|rfl <;> nlinarith only [split,hs,hP]
    exact lt_of_mul_lt_mul_left h (Nat.zero_le _)

theorem cubic_product (a : ℤ) :
    (a^3+1034*a^2+227708*a-23376680)*(a^3-1034*a^2+227708*a+23376680) =
      (a^2-204580)^3-49*22752^2*(a^2-204580)+240*22752^3 := by ring

theorem carry_supplies_row {p q : ℕ} (hp : p.Prime) (hq : q≠0) (hd : p∣q)
    (hsize : 2*q < p^3) (hc : p^2 ≤ 2*(q%p^2)) :
    q.factorization p ≤ q.centralBinom.factorization p :=
  (CubicResidual.valuation_sufficient_iff hp hq hd hsize).mpr hc

end SexticPhases

#print axioms SexticPhases.integer_phase
#print axioms SexticPhases.upper_half_phase
#print axioms SexticPhases.cubic_product
#print axioms SexticPhases.carry_supplies_row
