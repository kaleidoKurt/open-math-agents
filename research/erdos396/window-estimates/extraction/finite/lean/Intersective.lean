import Mathlib

/-! The classical degree-six intersective example from Borevich and Shafarevich,
Number Theory (1966), p. 3, as cited in Lê and Spencer, Intersective polynomials
and Diophantine approximation II, Example 4.
https://home.olemiss.edu/~leth/papers/intersective_polynomials_II_2.pdf
We give an elementary lifting proof working entirely with finite congruences. -/
namespace Erdos396.Intersective

def F {R : Type*} [CommRing R] (x : R) : R := (x^2-13)*(x^2-17)*(x^2-221)

private def quad (A B C x : ℤ) := A*x^2+B*x+C

/-- A simple quadratic root lifts using a fixed inverse of its derivative modulo p. -/
private theorem lift_quad (p A B C x z : ℤ) (hx : p ∣ quad A B C x)
    (hz : p ∣ 1-z*(2*A*x+B)) (k : ℕ) : ∃ y : ℤ, p^k ∣ quad A B C y := by
  suffices h : ∀ n : ℕ, ∃ y : ℤ, p^(n+1) ∣ quad A B C y ∧ p ∣ 1-z*(2*A*y+B) by
    obtain ⟨y,hy,_⟩ := h k
    exact ⟨y,(pow_dvd_pow p (Nat.le_succ k)).trans hy⟩
  intro n
  induction n with
  | zero => exact ⟨x,by simpa using hx,hz⟩
  | succ n ih =>
    obtain ⟨y,hy,hd⟩ := ih
    let t := quad A B C y
    have ht : p ∣ t := (dvd_pow_self p (Nat.succ_ne_zero n)).trans hy
    have hr : p ∣ 1-z*(2*A*y+B)+A*z^2*t := dvd_add hd (dvd_mul_of_dvd_right ht _)
    refine ⟨y-z*t,?_,?_⟩
    · have he : quad A B C (y-z*t)=t*(1-z*(2*A*y+B)+A*z^2*t) := by dsimp [t,quad]; ring
      rw [he,pow_succ p (n+1)]
      exact mul_dvd_mul hy hr
    · rw [show 1-z*(2*A*(y-z*t)+B)=(1-z*(2*A*y+B))+(2*A*z^2)*t by ring]
      exact dvd_add hd (dvd_mul_of_dvd_right ht _)

private theorem two_root (k : ℕ) : ∃ y : ℤ, (2:ℤ)^k ∣ y^2-17 := by
  obtain ⟨u,hu⟩ := lift_quad 2 4 1 (-1) 1 1 (by decide) (by decide) k
  refine ⟨1+8*u,?_⟩
  rw [show (1+8*u)^2-17=16*quad 4 1 (-1) u by dsimp [quad]; ring]
  exact dvd_mul_of_dvd_right hu 16

private theorem square_lift {p : ℕ} [Fact p.Prime] (hp2 : (2:ZMod p)≠0)
    (a : ℤ) (ha : (a:ZMod p)≠0) (hs : IsSquare (a:ZMod p)) (k : ℕ) :
    ∃ y : ℤ, (p:ℤ)^k ∣ y^2-a := by
  obtain ⟨r,hr⟩ := hs
  have hnon : r≠0 := by rintro rfl; simp_all
  let z : ZMod p := (2*r)⁻¹
  obtain ⟨x,hx⟩ := ZMod.intCast_surjective r
  obtain ⟨w,hw⟩ := ZMod.intCast_surjective z
  have hroot : (p:ℤ)∣quad 1 0 (-a) x := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [quad,hx,hr,pow_two]
  have hinv : (p:ℤ)∣1-w*(2*1*x+0) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [hw,hx]; simp only [add_zero,z,inv_mul_cancel₀ (mul_ne_zero hp2 hnon),sub_self]
  obtain ⟨y,hy⟩ := lift_quad p 1 0 (-a) x w hroot hinv k
  exact ⟨y,by simpa [quad,sub_eq_add_neg] using hy⟩

private theorem prime_nonzero {p a : ℕ} [Fact p.Prime] (ha : a.Prime) (hpa : p≠a) :
    (a:ZMod p)≠0 := by
  intro hz
  exact hpa ((Nat.prime_dvd_prime_iff_eq Fact.out ha).mp ((ZMod.natCast_eq_zero_iff ..).mp hz))

private theorem prime_power_root (p k : ℕ) (hp : p.Prime) : ∃ y : ℤ, (p:ℤ)^k ∣ F y := by
  let : Fact p.Prime := ⟨hp⟩
  have pick13 : (∃ y : ℤ, (p:ℤ)^k ∣ y^2-13) → ∃ y : ℤ, (p:ℤ)^k ∣ F y := by
    rintro ⟨y,hy⟩; exact ⟨y,dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hy _) _⟩
  have pick17 : (∃ y : ℤ, (p:ℤ)^k ∣ y^2-17) → ∃ y : ℤ, (p:ℤ)^k ∣ F y := by
    rintro ⟨y,hy⟩; exact ⟨y,dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hy _) _⟩
  by_cases h2 : p=2
  · subst p; exact pick17 (two_root k)
  have hp2 : (2:ZMod p)≠0 := prime_nonzero Nat.prime_two h2
  by_cases h13 : p=13
  · subst p
    obtain ⟨y,hy⟩ := lift_quad 13 1 0 (-17) 2 10 (by decide) (by decide) k
    exact pick17 ⟨y,by simpa [quad,sub_eq_add_neg] using hy⟩
  have hn13 : (13:ZMod p)≠0 := prime_nonzero (by decide : Nat.Prime 13) h13
  by_cases h17 : p=17
  · subst p
    obtain ⟨y,hy⟩ := lift_quad 17 1 0 (-13) 8 16 (by decide) (by decide) k
    exact pick13 ⟨y,by simpa [quad,sub_eq_add_neg] using hy⟩
  have hn17 : (17:ZMod p)≠0 := prime_nonzero (by decide : Nat.Prime 17) h17
  by_cases s13 : IsSquare (13:ZMod p)
  · exact pick13 (square_lift hp2 13 (by simpa using hn13) (by simpa using s13) k)
  by_cases s17 : IsSquare (17:ZMod p)
  · exact pick17 (square_lift hp2 17 (by simpa using hn17) (by simpa using s17) k)
  have he : (221:ZMod p)=(13:ZMod p)*17 := by norm_num
  have hr : IsSquare (221:ZMod p) := by
    by_contra h
    have hneg := quadraticChar_neg_one_iff_not_isSquare.mpr h
    rw [he,map_mul,quadraticChar_neg_one_iff_not_isSquare.mpr s13,
      quadraticChar_neg_one_iff_not_isSquare.mpr s17] at hneg
    norm_num at hneg
  obtain ⟨y,hy⟩ := square_lift hp2 221 (by simpa [he] using mul_ne_zero hn13 hn17) (by simpa using hr) k
  exact ⟨y,dvd_mul_of_dvd_right hy _⟩

private theorem modular_root (q : ℕ) : 0<q → ∃ x : ZMod q, F x=0 := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    intro _
    obtain ⟨y,hy⟩ := prime_power_root p k hp
    refine ⟨(y:ZMod (p^k)),?_⟩
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd (F y) (p^k)).mpr (by exact_mod_cast hy)
    simpa [F] using he
  | coprime u v hu hv hc ihu ihv =>
    intro _
    obtain ⟨x,hx⟩ := ihu (by omega)
    obtain ⟨y,hy⟩ := ihv (by omega)
    let e := ZMod.chineseRemainder hc
    refine ⟨e.symm (x,y),e.injective ?_⟩
    simp only [F,map_mul,map_sub,map_pow,map_ofNat,e.apply_symm_apply,map_zero]
    exact Prod.ext hx hy

/-- The classical sextic has a nonnegative representative at every positive modulus. -/
theorem every_modulus (q : ℕ) (hq : 0<q) : ∃ r : ℕ, (q:ℤ) ∣ F (r:ℤ) := by
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨x,hx⟩ := modular_root q hq
  refine ⟨x.val,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  simpa [F] using hx

theorem no_rational_root (x : ℚ) : F x ≠ 0 := by
  have no (a : ℕ) (ha : ¬IsSquare a) : x^2≠a := by
    intro he
    exact ha (Rat.isSquare_natCast_iff.mp ⟨x,by simpa [pow_two] using he.symm⟩)
  have h13 := no 13 (by decide +kernel)
  have h17 := no 17 (by decide +kernel)
  have h221 := no 221 (by decide +kernel)
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h13) (sub_ne_zero.mpr h17)) (sub_ne_zero.mpr h221)

end Erdos396.Intersective
#print axioms Erdos396.Intersective.every_modulus
#print axioms Erdos396.Intersective.no_rational_root
