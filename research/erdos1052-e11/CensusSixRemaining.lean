import CensusParent
import PiecesPresent221

/-! The next verified 37-present pattern and the six remaining calculations. -/
namespace OMA.ElevenVerifiedCensus
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound

/-- A 37-present candidate with exactly three primes paying the residual
three-adic cost must split that cost as three, one and one. -/
theorem only_present_triple {a : ℕ} {T : Finset ℕ} (ha : 262 ≤ a) (pr : InitialPrime T)
    (balance : ElevenPartitionStart.balance a T) (no257 : ∀ p ∈ T, ¬257 ∣ p+1)
    (budget : ∑ p ∈ T, cost p = 5) (h37 : 37 ∈ T)
    (three : ((T.erase 37).filter (fun p => 3 ∣ p+1)).card = 3) :
    encode (partition (T.erase 37)) = [3,1,1] := by
  obtain ⟨mem, r⟩ := present_start pr balance no257 budget h37
  have n221 := fun e => present_job_excluded ha pr balance no257 budget h37 e ElevenPiecesPresent221.certified
  have length := length_eq r
  change (encode (partition (T.erase 37))).length = _ at length
  have len := length.trans ((recipient_count _ (bounded_cost (r.state.total.le.trans r.small))).trans three)
  have table : ∀ p ∈ jobs true, p.length = 3 → p ≠ [2,2,1] → p = [3,1,1] := by decide
  exact table _ mem len n221

def final_six (side : Bool) : List (List ℕ) :=
  if side then [[3,1,1],[2,1,1,1],[1,1,1,1,1]]
  else [[3,1],[2,1,1],[1,1,1,1]]

/-- Three further root checks on each side suffice for the full normalized exclusion. -/
theorem remaining_of_six (side : Bool)
    (done : ∀ parts ∈ final_six side, ∃ fuel, run side fuel (start side parts) = true) :
    RemainingChecked side := by
  apply remaining_of_seven
  intro parts mem
  cases side
  · exact done parts mem
  · change parts ∈ [[3,1,1],[2,2,1],[2,1,1,1],[1,1,1,1,1]] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact done _ (by decide)
    · exact ⟨56, ElevenPiecesPresent221.certified⟩
    · exact done _ (by decide)
    · exact done _ (by decide)

#print axioms only_present_triple
#print axioms remaining_of_six
end OMA.ElevenVerifiedCensus

namespace OMA.ElevenParent
open ElevenCensusReplay ElevenVerifiedCensus

/-- Completing the six finite searches proves the desk's original exponent bound. -/
theorem assigned_from_six (h : ∀ side : Bool, ∀ parts ∈ final_six side,
    ∃ fuel, run side fuel (start side parts) = true) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 :=
  ElevenVerifiedCensusR3.assigned_step OMA.solution
    (remaining_of_six true (h true)) (remaining_of_six false (h false))

#print axioms assigned_from_six
end OMA.ElevenParent
