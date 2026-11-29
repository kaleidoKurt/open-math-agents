import Whole283Solution
import OriginalMinimumClassification
import Minimum191
import Minimum281

/-! The three-minimum classification is due to RGerhardt-Pressmind, PR 97587.
The independent proofs for 191 and 281 are PRs 107455 and 107144.
The direct 283 certificate supplies the final case for this entire residual. -/
theorem OMA.checkedThirdResidual : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1.H4 :=
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1.main OMPOriginalMinimumClassification.OMA.solution
    OMPMinimum191.OMA.solution OMPMinimum281.OMA.solution LTSMinimum283.OMA.solution

#print axioms OMA.checkedThirdResidual
