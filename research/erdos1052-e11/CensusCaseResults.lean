import PiecesPresent41
import PiecesPresent32
import PiecesAbsent22

/-! Additional checked partitions in the exponent-eleven case of Erdős 1052. -/
namespace OMA.ElevenVerifiedCensus
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound

/-- When 37 is present, at least three distinct remaining primes have successors divisible by 3. -/
theorem present_three_recipients {a : ℕ} {T : Finset ℕ} (ha : 262 ≤ a) (pr : InitialPrime T)
    (balance : ElevenPartitionStart.balance a T) (no257 : ∀ p ∈ T, ¬257 ∣ p+1)
    (budget : ∑ p ∈ T, cost p = 5) (h37 : 37 ∈ T) :
    3 ≤ ((T.erase 37).filter (fun p => 3 ∣ p+1)).card := by
  obtain ⟨mem, r⟩ := present_start pr balance no257 budget h37
  have n5 := present_partition_exclusion ha pr balance no257 budget h37
  have n41 := fun e => present_job_excluded ha pr balance no257 budget h37 e ElevenPiecesPresent41.certified
  have n32 := fun e => present_job_excluded ha pr balance no257 budget h37 e ElevenPiecesPresent32.certified
  have table : ∀ parts ∈ jobs true, parts ≠ [5] → parts ≠ [4,1] → parts ≠ [3,2] →
      3 ≤ parts.length := by decide
  have length := table _ mem n5 n41 n32
  have same := length_eq r
  change (encode (partition (T.erase 37))).length = _ at same
  exact length.trans_eq (same.trans (recipient_count _ (bounded_cost (r.state.total.le.trans r.small))))

/-- With 37 absent, two remaining primes cannot each supply two factors of 3. -/
theorem absent_not_two_pairs {a : ℕ} {T : Finset ℕ} (ha : 262 ≤ a) (pr : InitialPrime T)
    (balance : ElevenPartitionStart.balance a T) (no257 : ∀ p ∈ T, ¬257 ∣ p+1)
    (budget : ∑ p ∈ T, cost p = 5) (no37 : 37 ∉ T) (h23 : 23 ∈ T) (h31 : 31 ∈ T) :
    encode (partition ((T.erase 23).erase 31)) ≠ [2,2] :=
  fun e => absent_job_excluded ha pr balance no257 budget no37 h23 h31 e ElevenPiecesAbsent22.certified

def outstanding (side : Bool) : List (List ℕ) :=
  if side then [[3,1,1],[2,2,1],[2,1,1,1],[1,1,1,1,1]]
  else [[3,1],[2,1,1],[1,1,1,1]]

/-- Four further evaluations with 37 and three without it suffice for the full normalized bound. -/
theorem remaining_of_seven (side : Bool)
    (done : ∀ parts ∈ outstanding side, ∃ fuel, run side fuel (start side parts) = true) :
    RemainingChecked side := by
  intro parts mem
  cases side
  · rw [remaining_jobs.2] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact done _ (by decide)
    · exact ⟨56, ElevenPiecesAbsent22.certified⟩
    · exact done _ (by decide)
    · exact done _ (by decide)
  · rw [remaining_jobs.1] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨56, ElevenPiecesPresent41.certified⟩
    · exact ⟨56, ElevenPiecesPresent32.certified⟩
    · exact done _ (by decide)
    · exact done _ (by decide)
    · exact done _ (by decide)
    · exact done _ (by decide)

#print axioms present_three_recipients
#print axioms absent_not_two_pairs
#print axioms remaining_of_seven
end OMA.ElevenVerifiedCensus
