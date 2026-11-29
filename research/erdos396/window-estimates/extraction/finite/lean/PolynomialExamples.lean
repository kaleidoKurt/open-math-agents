import PolynomialAlignment

/-! Polynomial and nonnegative integer examples of the congruence criterion. -/
namespace Erdos396.CongruenceSupply
open Erdos396.Progression

theorem integer_polynomial_respects (P : Polynomial ℤ) :
    RespectsRoots (fun x => (P.eval (x:ℤ)).natAbs) := by
  intro q x y hxy hx
  have hi : (x:ℤ) ≡ (y:ℤ) [ZMOD (q:ℤ)] := Int.natCast_modEq_iff.mpr hxy
  have hd := (Int.modEq_iff_dvd.mp hi).trans (Polynomial.sub_dvd_eval_sub (y:ℤ) (x:ℤ) P)
  have he : (q:ℤ) ∣ P.eval (x:ℤ) := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hx)
  have hy : (q:ℤ) ∣ P.eval (y:ℤ) := by simpa using dvd_add hd he
  exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hy)

theorem integer_polynomial_criterion (P : Polynomial ℤ)
    (noOddRoot : ∀ h : ℕ, P.eval ((2*h+1:ℕ):ℤ) ≠ 0)
    (admissible : ∀ q : ℕ, 0<q → ∃ r : ℕ, q ∣ (P.eval ((2*r:ℕ):ℤ)).natAbs) :
    (type_of% @Erdos727.erdos_727) ↔ RootSupply (fun x => (P.eval (x:ℤ)).natAbs) :=
  original_iff_root_supply (integer_polynomial_respects P)
    (fun h => Int.natAbs_pos.mpr (noOddRoot h)) admissible

/-- Each small prime may independently select the site n or n+1. Requiring
one literal residue class for their product modulus is unnecessary. -/
theorem erdos727_iff_adjacent_product :
    (type_of% @Erdos727.erdos_727) ↔
      ∀ M q : ℕ, 0 < q → ∃ n, Descending M n ∧ q ∣ n*(n+1) := by
  constructor
  · intro h M q hq
    obtain ⟨n,hw,hn⟩ := all_residues h M q 0 hq
    exact ⟨n,hw,dvd_mul_of_dvd_left (Nat.modEq_zero_iff_dvd.mp hn) _⟩
  · intro h
    let f (x : ℕ) := x*(x+2)
    have hresp : RespectsRoots f := by
      intro q x y hxy hx
      have hm : f x ≡ f y [MOD q] := hxy.mul (hxy.add_right 2)
      exact Nat.modEq_zero_iff_dvd.mp (hm.symm.trans (Nat.modEq_zero_iff_dvd.mpr hx))
    apply original_of_root_supply hresp (fun h => by dsimp [f]; positivity)
    intro M q hq
    obtain ⟨n,hw,hh⟩ := h M q hq
    refine ⟨n,hw,?_⟩
    rw [show f (2*n)=n*(n+1)*4 by dsimp [f]; ring]
    exact dvd_mul_of_dvd_left hh _

end Erdos396.CongruenceSupply
#print axioms Erdos396.CongruenceSupply.integer_polynomial_criterion
#print axioms Erdos396.CongruenceSupply.erdos727_iff_adjacent_product
