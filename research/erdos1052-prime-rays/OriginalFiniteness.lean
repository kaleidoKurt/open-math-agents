import LiftedPrimes
import UnaryResiduePotential

/-! # Three arithmetic bounds equivalent to the original Erdős problem

Write u=v₂(q+1), r=(q+1)/2ᵘ. The third bound counts only simple q with
r also simple, r and q in the same class 1 or 3 modulo five, and u
outside the classes 3 and 7 modulo 32760. The kernel theorem starts
at 32 | q+1. With the independent finite {1,5} prime-ray calculation,
the sharpened threshold is 512 | q+1. All three uniform estimates are open.
-/
namespace OriginalFiniteness

theorem residue_bound : ShiftPotential.ResidueBound :=
  UnaryResiduePotential.bounded_potential

theorem root_iff :
    (type_of% @_root_.Erdos1052.erdos_1052) ↔
      OMA.R_Erdos1052_erdos_1052_R2.H1 ∧
      OMA.R_Erdos1052_erdos_1052_R2_H2_R3.H1 ∧ LiftedPrimes.KeptCount 32 :=
  LiftedPrimes.root_iff_32 residue_bound

theorem root_iff_512 (oneFive : PrimeRayFour.NoOneFive) :
    (type_of% @_root_.Erdos1052.erdos_1052) ↔
      OMA.R_Erdos1052_erdos_1052_R2.H1 ∧
      OMA.R_Erdos1052_erdos_1052_R2_H2_R3.H1 ∧ LiftedPrimes.KeptCount 512 :=
  LiftedPrimes.root_iff_512 oneFive residue_bound

end OriginalFiniteness
#print axioms OriginalFiniteness.residue_bound
#print axioms OriginalFiniteness.root_iff
#print axioms OriginalFiniteness.root_iff_512
