import Mathlib

/-! Exact cyclotomic factors at odd exponents and coprimality of the
resulting polynomial pencil, before any specializations to integer values. -/
namespace Erdos396.Pencil
open Finset Polynomial

theorem extra_divisors {g : ℕ} (hg : Odd g) :
    (2*g).divisors \ g.divisors = g.divisors.image (fun h => 2*h) := by
  have h0 : g≠0 := by obtain ⟨k,hk⟩ := hg; omega
  have hg2 : 2*g≠0 := Nat.mul_ne_zero (by decide) h0
  ext x
  rw [Finset.mem_sdiff,Finset.mem_image]
  constructor
  · rintro ⟨hd,hn⟩
    have hxd := (Nat.mem_divisors.mp hd).1
    by_cases h2 : 2∣x
    · obtain ⟨a,ha⟩ := h2
      rw [ha] at hxd
      exact ⟨a,Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hxd,h0⟩,ha.symm⟩
    · have ho : Odd x := Nat.odd_iff.mpr (by rw [Nat.dvd_iff_mod_eq_zero] at h2; omega)
      exact False.elim (hn (Nat.mem_divisors.mpr ⟨ho.coprime_two_right.dvd_of_dvd_mul_left hxd,h0⟩))
  · rintro ⟨a,ha,rfl⟩
    refine ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp ha).1,hg2⟩,?_⟩
    intro d
    exact hg.not_two_dvd_nat ((dvd_mul_right 2 a).trans (Nat.mem_divisors.mp d).1)

/-- X^g+1 is the product over h|g of Φ_(2h). -/
theorem odd_cyclotomic_int {g : ℕ} (hg : Odd g) :
    (X^g+1 : ℤ[X])=∏ h ∈ g.divisors, cyclotomic (2*h) ℤ := by
  have h0 : g≠0 := by obtain ⟨k,hk⟩ := hg; omega
  have h := X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ
    (dvd_mul_left g 2) (Nat.mul_ne_zero (by decide) h0)
  rw [extra_divisors hg,Finset.prod_image (by intro i _ j _ he; change 2*i=2*j at he; omega)] at h
  have hne : (X^g-1 : ℤ[X])≠0 := by
    intro hz
    have he := congrArg (Polynomial.eval (0:ℤ)) hz
    simp [h0] at he
  apply mul_left_cancel₀ hne
  rw [h]
  rw [show 2*g=g*2 by omega,pow_mul]
  ring

/-- Arbitrary coefficient specialization, including every integer base B,
and arbitrary powers in the composition. -/
theorem odd_factorization {R : Type*} [CommRing R] {g : ℕ} (hg : Odd g) (T : R[X]) :
    T^g+1=∏ h ∈ g.divisors, (cyclotomic (2*h) R).comp T := by
  have H := congrArg (fun P : ℤ[X] => P.map (Int.castRingHom R)) (odd_cyclotomic_int hg)
  simp only [Polynomial.map_add,Polynomial.map_pow,map_X,Polynomial.map_one,
    Polynomial.map_prod,map_cyclotomic] at H
  simpa only [add_comp,pow_comp,X_comp,one_comp,Polynomial.prod_comp] using congrArg (fun P : R[X] => P.comp T) H

theorem factor_dvd_pencil {R : Type*} [CommRing R] {g m h : ℕ} (hg : Odd g)
    (hh : h∣g) (a B : R) :
    (cyclotomic (2*h) R).comp (C B*X^m) ∣ C (a*B^g)*X^(m*g)+C a := by
  have h0 : g≠0 := by obtain ⟨k,hk⟩ := hg; omega
  have ht : (cyclotomic (2*h) R).comp (C B*X^m) ∣ (C B*X^m)^g+1 := by
    rw [odd_factorization hg]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨hh,h0⟩)
  convert dvd_mul_of_dvd_right ht (C a) using 1
  rw [mul_add,mul_one,mul_pow,← pow_mul,← map_pow,← mul_assoc,← map_mul]

/-- Composing a Bézout identity preserves it. -/
theorem same_site {h k : ℕ} (hne : h≠k) (T : ℚ[X]) :
    IsCoprime ((cyclotomic (2*h) ℚ).comp T) ((cyclotomic (2*k) ℚ).comp T) :=
  (cyclotomic.isCoprime_rat (by omega : 2*h≠2*k)).map (compRingHom T)

/-- Any two divisors belonging to distinct constant translates of a common
pencil are coprime, independently of their degrees and normalization. -/
theorem cross_site {K : Type*} [Field K] (P : K[X]) {a b : K} (hab : a≠b)
    {F G : K[X]} (hF : F∣P+C a) (hG : G∣P+C b) : IsCoprime F G := by
  have h : IsCoprime (P+C a) (P+C b) := by
    refine ⟨C (a-b)⁻¹,-C (a-b)⁻¹,?_⟩
    calc
      _ = C (a-b)⁻¹*(C a-C b) := by ring
      _ = 1 := by rw [← map_sub,← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr hab),map_one]
  exact (h.of_isCoprime_of_dvd_left hF).of_isCoprime_of_dvd_right hG

#print axioms odd_cyclotomic_int
#print axioms odd_factorization
#print axioms factor_dvd_pencil
#print axioms same_site
#print axioms cross_site
end Erdos396.Pencil
