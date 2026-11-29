import PackedVectors

/-! Effective bounds for all integer arguments z≥8 by Horner positivity. -/
open Polynomial Erdos396.Horner
namespace Erdos396.Top1155
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

private theorem certL : safe L = true ∧ 0<ev (8:ℤ) L := by decide +kernel
private theorem certU : safe U = true ∧ 0<ev (8:ℤ) U := by decide +kernel
private theorem certG : safe G = true ∧ 0<ev (8:ℤ) G := by decide +kernel

theorem numericBounds {z : ℤ} (hz : 8 ≤ z) :
    8*z < ev z R ∧ z*ev z R < 394*ev z S ∧ z^3 < ev z S := by
  have pL := cert_pos L certL.1 certL.2 hz
  have pU := cert_pos U certU.1 certU.2 hz
  have pG := cert_pos G certG.1 certG.2 hz
  have a := check_eq z L (add R (scale (-8) (mon 1))) (by decide +kernel)
  have b := check_eq z U (add (scale 394 S) (scale (-1) (mul (mon 1) R))) (by decide +kernel)
  have c := check_eq z G (add S (scale (-1) (mon 3))) (by decide +kernel)
  simp only [ev_add,ev_mul,ev_mon,ev_scale,Int.cast_id,pow_one] at a b c
  exact ⟨by linarith only [a,pL],by linarith only [b,pU],by linarith only [c,pG]⟩
end Erdos396.Top1155
#print axioms Erdos396.Top1155.numericBounds
