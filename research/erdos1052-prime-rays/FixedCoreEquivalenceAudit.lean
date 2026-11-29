import FixedCoreEquivalence

/-! Independent checks of both equivalences, using the type of the registered root. -/
example : _root_.OMA.R_Erdos1052_erdos_1052_R2.H2 ↔
    _root_.OMA.R_Erdos1052_erdos_1052_R2_H2_R3.H1 ∧ _root_.FixedCore128.LongShiftCount :=
  _root_.FixedCoreEquivalence.fixed_core_iff

example : (type_of% @_root_.Erdos1052.erdos_1052) ↔
    _root_.OMA.R_Erdos1052_erdos_1052_R2.H1 ∧
    _root_.OMA.R_Erdos1052_erdos_1052_R2_H2_R3.H1 ∧ _root_.FixedCore128.LongShiftCount :=
  _root_.FixedCoreEquivalence.root_iff

#print axioms FixedCoreEquivalence.unitaryPerfect_of_balance
#print axioms FixedCoreEquivalence.fixed_core_iff
#print axioms FixedCoreEquivalence.root_iff
