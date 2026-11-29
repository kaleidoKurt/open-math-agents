import CensusSixRemaining
import PiecesAbsent31

/-! The 37-absent three-plus-one partition and the remaining five root checks. -/
namespace OMA.ElevenVerifiedCensus
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound

/-- After removing 23 and 31, at least three different primes must supply the
four remaining factors of three whenever 37 is absent. -/
theorem absent_three_recipients {a : ℕ} {T : Finset ℕ} (ha : 262 ≤ a) (pr : InitialPrime T)
    (balance : ElevenPartitionStart.balance a T) (no257 : ∀ p ∈ T, ¬257 ∣ p+1)
    (budget : ∑ p ∈ T, cost p = 5) (no37 : 37 ∉ T) (h23 : 23 ∈ T) (h31 : 31 ∈ T) :
    3 ≤ (((T.erase 23).erase 31).filter (fun p => 3 ∣ p+1)).card := by
  obtain ⟨mem, r⟩ := absent_start pr balance no257 budget no37 h23 h31
  have n4 := absent_partition_exclusion ha pr balance no257 budget no37 h23 h31
  have n22 := absent_not_two_pairs ha pr balance no257 budget no37 h23 h31
  have n31 := fun e => absent_job_excluded ha pr balance no257 budget no37 h23 h31 e ElevenPiecesAbsent31.certified
  have table : ∀ parts ∈ jobs false, parts ≠ [4] → parts ≠ [3,1] → parts ≠ [2,2] →
      3 ≤ parts.length := by decide
  have length := table _ mem n4 n31 n22
  have same := length_eq r
  change (encode (partition ((T.erase 23).erase 31))).length = _ at same
  exact length.trans_eq (same.trans (recipient_count _ (bounded_cost (r.state.total.le.trans r.small))))

def final_five (side : Bool) : List (List ℕ) :=
  if side then [[3,1,1],[2,1,1,1],[1,1,1,1,1]]
  else [[2,1,1],[1,1,1,1]]

/-- Three checks with 37 present and two with 37 absent imply the full normalized bound. -/
theorem remaining_of_five (side : Bool)
    (done : ∀ parts ∈ final_five side, ∃ fuel, run side fuel (start side parts) = true) :
    RemainingChecked side := by
  apply remaining_of_six
  intro parts mem
  cases side
  · change parts ∈ [[3,1],[2,1,1],[1,1,1,1]] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact ⟨56, ElevenPiecesAbsent31.certified⟩
    · exact done _ (by decide)
    · exact done _ (by decide)
  · exact done parts mem

#print axioms absent_three_recipients
#print axioms remaining_of_five
end OMA.ElevenVerifiedCensus

namespace OMA.ElevenParent
open ElevenCensusReplay ElevenVerifiedCensus

/-- Completing the five finite searches proves the desk's original exponent bound. -/
theorem assigned_from_five (h : ∀ side : Bool, ∀ parts ∈ final_five side,
    ∃ fuel, run side fuel (start side parts) = true) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 :=
  ElevenVerifiedCensusR3.assigned_step OMA.solution
    (remaining_of_five true (h true)) (remaining_of_five false (h false))

#print axioms assigned_from_five
end OMA.ElevenParent
