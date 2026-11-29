import Cyclo1155
import NumericSigns

open Polynomial Erdos396.Horner
namespace Erdos396.Top1155
theorem bounds {z : ℤ} (hz : 8≤z) :
    8*z < ev z R ∧ z*ev z R < 394*(ev z H)^2 ∧ z^3 < (ev z H)^2 := by
  simpa only [squares] using numericBounds hz
end Erdos396.Top1155
#print axioms Erdos396.Top1155.bounds
