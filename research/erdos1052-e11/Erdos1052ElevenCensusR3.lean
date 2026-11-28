import Erdos1052ElevenCensus
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3

/-!
# The remaining census jobs for the exact R3 reduction

The generic census proves unconditional exclusions for [5] with 37 present
and [4] with 37 absent. The following implications record precisely the six
and four further kernel computations needed for the two exponent bounds in
PR #43647. The original exponent-eleven step also uses its structural H1.
-/
namespace OMA.ElevenVerifiedCensusR3
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenVerifiedCensus

theorem present_child (six : RemainingChecked true) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3.H2 := by
  refine ⟨0,?_⟩
  intro a T _ha16 ha _sieve primes balance consumed _single19 budget h37
  obtain ⟨mem,r⟩ := present_start primes balance (fun p hp => (consumed p hp).2) budget h37
  obtain ⟨fuel,yes⟩ := all_from_remaining true six _ mem
  exact (ElevenReplayCap.closed_of_replay ha fuel _ _ yes r).elim

theorem absent_child (four : RemainingChecked false) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3.H3 := by
  refine ⟨0,?_⟩
  intro a T _ha16 ha _sieve primes balance consumed _single19 budget no37 h23 h31
  obtain ⟨mem,r⟩ := absent_start primes balance (fun p hp => (consumed p hp).2) budget no37 h23 h31
  obtain ⟨fuel,yes⟩ := all_from_remaining false four _ mem
  exact (ElevenReplayCap.closed_of_replay ha fuel _ _ yes r).elim

theorem assigned_step
    (structural : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3.H1)
    (six : RemainingChecked true) (four : RemainingChecked false) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 :=
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3.main
    structural (present_child six) (absent_child four)

#print axioms present_child
#print axioms absent_child
#print axioms assigned_step
end OMA.ElevenVerifiedCensusR3
