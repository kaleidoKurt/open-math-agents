import PairClassJoined
import PairMinimum61
import Pair71Checked
import Pair73Solution

example : _root_.OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H3_R1.H1 := SourcePairClassification.OMA.solution
example : _root_.OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H3_R1.H2 := SourcePairMinimum61.OMA.solution
example : _root_.OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H3_R1.H3 := _root_.OMA.solution
example : _root_.OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H3_R1.H4 := LTSPair73.OMA.solution

/-! The least-prime classification is drdedge’s proof in PR 117913. CBaquero registered the split in PR 82796. -/
theorem Pair23And31.checkedTwoOneOne : _root_.OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1.H3 :=
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H3_R1.main SourcePairClassification.OMA.solution SourcePairMinimum61.OMA.solution _root_.OMA.solution LTSPair73.OMA.solution
#print axioms Pair23And31.checkedTwoOneOne
