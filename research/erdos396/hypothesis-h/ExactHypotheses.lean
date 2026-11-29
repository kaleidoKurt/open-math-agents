import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R3
import FormalConjectures.Wikipedia.Schinzel
/-! Catalogue type and reduction guard. -/
example : _root_.OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R3.H1 = (type_of% @_root_.Schinzel.schinzel_conjecture) := rfl
example : _root_.OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R3.H1 → _root_.OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R3.H2 → _root_.OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1.H2 := @_root_.OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R3.main
#print axioms OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R3.main
