import Actual165

/-! A composite cyclotomic row whose large prime factor pays a full interval of signed shifts. -/
open Polynomial Erdos396.Horner
namespace Erdos396.Rows165
set_option maxRecDepth 65536

theorem example_composite_row :
    Nat.Prime 11737870057 ∧
    (cyclotomic 22 ℤ).eval 14 = 23*11737870057 ∧
    ∀ s : ℕ, 14^165+1-14 ≤ s → s ≤ 14^165+1+14 →
      11737870057 ∣ s.centralBinom := by
  have hp : Nat.Prime 11737870057 := by norm_num
  have hv : (cyclotomic (2*11) ℤ).eval 14 = 23*11737870057 := by
    rw [← eval_row (h:=11) (by decide)]
    decide
  refine ⟨hp,hv, fun s hs0 hs1 => ?_⟩
  have h1 : 1 ≤ s.centralBinom.factorization 11737870057 := by
    apply single_large_prime (h:=11) (z:=14) (A:=1) (b:=23) (shift:=(s:ℤ)-(14^165+1))
      (by decide) (by decide) (by decide) hp hv (by ring)
    · rw [abs_le]
      constructor <;> omega
    · decide
  exact (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero s)).mpr h1

end Erdos396.Rows165
#print axioms Erdos396.Rows165.example_composite_row
