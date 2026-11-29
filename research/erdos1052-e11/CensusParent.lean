import CensusCaseResults
import Erdos1052ElevenCensusR3
import CensusStructuralEvidence

/-! Connect the structural proof and the certified numerical search to the assigned bound. -/
namespace OMA.ElevenParent
open ElevenCensusReplay ElevenVerifiedCensus

/-- Any additional certificates that cover the remaining cases prove the exact registered exponent bound. -/
theorem assigned_from_seven (h : ∀ side : Bool, ∀ parts ∈ outstanding side,
    ∃ fuel, run side fuel (start side parts) = true) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 :=
  ElevenVerifiedCensusR3.assigned_step OMA.solution
    (remaining_of_seven true (h true)) (remaining_of_seven false (h false))

#print axioms assigned_from_seven
end OMA.ElevenParent
