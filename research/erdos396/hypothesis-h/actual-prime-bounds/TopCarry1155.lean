import Bounds1155
import NormalizedBounds

/-! The cofactor of a true prime factor may grow up to the square-root threshold. -/
open Polynomial Erdos396.Horner Erdos396.InteriorPrime
namespace Erdos396.Top1155
set_option maxRecDepth 65536

private theorem ev_mod {z t m : ℤ} (q : z ≡ t [ZMOD m]) (s : List ℤ) :
    ev z s ≡ ev t s [ZMOD m] := by
  induction s with
  | nil => rfl
  | cons a s ih => exact (Int.ModEq.refl _).add (q.mul ih)

/-- For A≡1 mod 8, each actual p|Φ₂₃₁₀(z) whose complementary factor satisfies
400 A b²≤z gives a Kummer carry at the square scale for ALL signed shifts |j|≤z.
The phase is 7/8 for every such cofactor. -/
theorem prime_carry {z A b p n : ℕ} {j : ℤ}
    (hz : 8 ≤ z) (hA : 0 < A) (hA8 : (A:ℤ) ≡ 1 [ZMOD 8])
    (hz8 : (z:ℤ) ≡ -1 [ZMOD 8]) (hp : p.Prime)
    (hrow : (cyclotomic 2310 ℤ).eval (z:ℤ) = b*(p:ℤ))
    (hsize : 400*A*b^2 ≤ z) (hshift : |j| ≤ (z:ℤ))
    (hsite : 8*(n:ℤ) = A*((z:ℤ)^1155+1)+8*j) :
    p^2 ≤ 2*(n%p^2) ∧ p ∣ n.centralBinom := by
  let zz := (z:ℤ)
  have hz' : (8:ℤ) ≤ zz := by dsimp [zz]; exact_mod_cast hz
  have hnH : ev zz H = b*(p:ℤ) := (H_at zz).trans hrow
  have h01 := ev_mod hz8 H
  rw [phase_value.2] at h01
  have hb_odd : Odd (b:ℤ) := by
    apply odd_factor_of_phase (p:=(p:ℤ))
    rwa [←hnH]
  have hq := ev_mod hz8 Q
  rw [phase_value.1] at hq
  have ph : (A:ℤ)*(b:ℤ)^2*ev zz Q ≡ 47 [ZMOD 8] := by simpa using (hA8.mul (unit_square hb_odd)).mul hq
  have phase : (8:ℤ) ≤ 2*(((A:ℤ)*(b:ℤ)^2*ev zz Q)%8) := by change _%8 = 47%8 at ph; omega
  have ⟨hlo,hup,hguard⟩ := bounds hz'
  have f := expansion zz
  rw [squares] at f
  exact cofactor_threshold hz hA hp hnH hsize hshift hsite f hlo hup hguard phase

end Erdos396.Top1155
#print axioms Erdos396.Top1155.prime_carry
