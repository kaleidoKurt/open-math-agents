import PrimeRayFour
import FixedCore512

/-! # The 512-divisibility criterion

The single computational premise below is the 1/5 prime-chain obstruction.
The finite graph calculation is given with the two independent checkers.
The 3/7 obstruction, the reduction to these two cases, the parity of pure
shifts outside a bounded exceptional set, and both implications for the
original conjecture are all proved in the imported Lean modules.
-/
namespace PrimeRay512

theorem fixed_core_iff (h15 : PrimeRayFour.NoOneFive) :
    OMA.R_Erdos1052_erdos_1052_R2.H2 ↔
      OMA.R_Erdos1052_erdos_1052_R2_H2_R3.H1 ∧ FixedCore512.LongShiftCount :=
  FixedCore512.fixed_core_iff (PrimeRayFour.wellFounded_of_noOneFive h15)

theorem root_iff (h15 : PrimeRayFour.NoOneFive) :
    (type_of% @_root_.Erdos1052.erdos_1052) ↔
      OMA.R_Erdos1052_erdos_1052_R2.H1 ∧
        OMA.R_Erdos1052_erdos_1052_R2_H2_R3.H1 ∧ FixedCore512.LongShiftCount :=
  FixedCore512.root_iff (PrimeRayFour.wellFounded_of_noOneFive h15)

end PrimeRay512
#print axioms PrimeRay512.fixed_core_iff
#print axioms PrimeRay512.root_iff
