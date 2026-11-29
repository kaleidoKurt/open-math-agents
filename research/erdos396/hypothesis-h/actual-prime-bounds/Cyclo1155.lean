import IdentifyTop

open Polynomial Erdos396.Horner
namespace Erdos396.Top1155
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

theorem squares (z : ℤ) : ev z S = (ev z H)^2 := by
  have v := check_eq z S (mul H H) (by decide +kernel)
  rw [ev_mul,←sq] at v
  exact v

theorem expansion {R' : Type*} [CommRing R'] (z:R') :
    z^1155+1=ev z Q*ev z S+ev z R := by
  have v := check_eq z (add (mon 1155) [1]) (add (mul Q S) R) (by decide +kernel)
  simpa only [ev_add,ev_mon,ev,Int.cast_one,mul_zero,add_zero,ev_mul] using v

theorem phase_value : ev (-1:ℤ) Q = 47 ∧ ev (-1:ℤ) H = 1 := by decide +kernel
end Erdos396.Top1155

#print axioms Erdos396.Top1155.top_row
#print axioms Erdos396.Top1155.expansion
#print axioms Erdos396.Top1155.phase_value
