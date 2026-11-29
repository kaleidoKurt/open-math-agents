import PackedVectors

/-! The top divisor is identified from Φ₃₃₀(X⁷) = Φ₂₃₁₀(X) Φ₃₃₀(X). -/
open Polynomial Erdos396.Horner
namespace Erdos396.Top1155
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

private def stretch : List ℤ → List ℤ
  | [] => []
  | a::s => a::0::0::0::0::0::0::stretch s

private theorem expanded (s : List ℤ) : ev (X:ℤ[X]) (stretch s) = expand ℤ 7 (ev X s) := by
  induction s with
  | nil => simp [stretch,ev]
  | cons a s ih =>
    simp only [stretch,ev,Int.cast_zero,zero_add,map_add,map_intCast,map_mul,expand_X,ih]
    ring

theorem top_row : ev (X:ℤ[X]) H = cyclotomic 2310 ℤ := by
  have c := Erdos396.Rows165.canonical (h:=165) (by decide +kernel)
  have ex := cyclotomic_expand_eq_cyclotomic_mul (n:=330) (p:=7) (by decide +kernel) (by decide +kernel) ℤ
  apply mul_right_cancel₀ (cyclotomic_ne_zero 330 ℤ)
  change ev X H*cyclotomic (2*165) ℤ = _
  rw [← c]
  have hx := check_eq (X:ℤ[X]) (mul H (Erdos396.Rows165.row 165)) (stretch (Erdos396.Rows165.row 165)) (by decide +kernel)
  rw [ev_mul,expanded,c] at hx
  rw [c]
  exact hx.trans ex

theorem eval_ev (s : List ℤ) (z : ℤ) : (ev (X:ℤ[X]) s).eval z = ev z s := by
  induction s with
  | nil => simp [ev]
  | cons a s ih => simp [ev,ih]

theorem H_at (z:ℤ) : ev z H = (cyclotomic 2310 ℤ).eval z := by rw [←top_row,eval_ev]

end Erdos396.Top1155
#print axioms Erdos396.Top1155.top_row
