import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace CommonSplit193

/-- The square of a unitary divisor represents the first term of the quadratic form. -/
def row (m d h k left right : ℕ) : Bool :=
  (List.range m).any fun s =>
    Nat.gcd s m == 1 &&
    (s^4+d*h^2+left*h*s^2)%m == ((k+right*h)*s^2)%m

def forbiddenUnits (m : ℕ) : Bool :=
  (List.range m).all fun h =>
    (List.range m).all fun k =>
      !(Nat.gcd h m == 1 && row m 193 h k 0 0 &&
        row m 73 h k 12 0 && row m 73 h k 0 12)

def moduli : List ℕ := [8,9,5,11,13,17,19,23]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem all_forbidden : moduli.all forbiddenUnits = true := by decide +kernel

theorem row_of_representation {m d h k left right s t : ℕ}
    (hm : 0 < m) (hh : Nat.Coprime h m) (hst : s*t = h)
    (heq : s^2+d*t^2+left*h = k+right*h) :
    row m d (h%m) (k%m) left right = true := by
  have hc : Nat.Coprime s m := hh.coprime_dvd_left ⟨t,hst.symm⟩
  have key : s^4+d*h^2+left*h*s^2 = (k+right*h)*s^2 := by
    rw [← heq, ← hst]
    ring
  unfold row
  apply List.any_eq_true.mpr
  refine ⟨s%m,List.mem_range.mpr (Nat.mod_lt _ hm),?_⟩
  simp only [Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_,?_⟩
  · rw [← Nat.gcd_rec m s, Nat.gcd_comm]
    exact hc
  · have rs := Nat.mod_modEq s m
    have rh := Nat.mod_modEq h m
    have rk := Nat.mod_modEq k m
    have lhs := ((rs.pow 4).add ((rh.pow 2).mul_left d)).add
      ((rh.mul_left left).mul (rs.pow 2))
    have rhs := (rk.add (rh.mul_left right)).mul (rs.pow 2)
    rw [key] at lhs
    exact lhs.trans rhs.symm

theorem no_coprime_denominator {m h k sl tl sc tc sr tr : ℕ}
    (hm : m ∈ moduli) (hl : sl*tl=h) (hc : sc*tc=h) (hr : sr*tr=h)
    (el : sl^2+73*tl^2+12*h=k) (ec : sc^2+193*tc^2=k)
    (er : sr^2+73*tr^2=k+12*h) : ¬ Nat.Coprime h m := by
  intro hg
  have hmpos : 0 < m := by
    simp [moduli] at hm
    omega
  have hbad := List.all_eq_true.mp all_forbidden m hm
  unfold forbiddenUnits at hbad
  have localban := List.all_eq_true.mp
    (List.all_eq_true.mp hbad (h%m) (List.mem_range.mpr (Nat.mod_lt _ hmpos)))
    (k%m) (List.mem_range.mpr (Nat.mod_lt _ hmpos))
  have hl' := row_of_representation (left:=12) (right:=0) hmpos hg hl (by simpa using el)
  have hc' := row_of_representation (left:=0) (right:=0) hmpos hg hc (by simpa using ec)
  have hr' := row_of_representation (left:=0) (right:=12) hmpos hg hr (by simpa using er)
  have hg' : Nat.gcd (h%m) m = 1 := by
    rw [← Nat.gcd_rec m h, Nat.gcd_comm]
    exact hg
  simp [hg', hl', hc', hr'] at localban

/-- Every common integral model forces these eight prime divisors of its denominator. -/
theorem mandatory_denominator {h k sl tl sc tc sr tr : ℕ}
    (hl : sl*tl=h) (hc : sc*tc=h) (hr : sr*tr=h)
    (el : sl^2+73*tl^2+12*h=k) (ec : sc^2+193*tc^2=k)
    (er : sr^2+73*tr^2=k+12*h) : 31870410 ∣ h := by
  have force (p e : ℕ) (hp : p.Prime) (hm : p^e ∈ moduli) : p ∣ h := by
    by_contra hn
    exact no_coprime_denominator hm hl hc hr el ec er
      ((hp.coprime_iff_not_dvd.mpr hn).symm.pow_right e)
  change Nat.lcm 2 (Nat.lcm 3 (Nat.lcm 5 (Nat.lcm 11
    (Nat.lcm 13 (Nat.lcm 17 (Nat.lcm 19 23)))))) ∣ h
  repeat' apply Nat.lcm_dvd
  · exact force 2 3 (by decide) (by decide)
  · exact force 3 2 (by decide) (by decide)
  all_goals exact force _ 1 (by decide) (by decide)

#print axioms mandatory_denominator
#print axioms all_forbidden
#print axioms no_coprime_denominator

end CommonSplit193
