import FiniteCounts

namespace Erdos396.ShortWindow
open Finset Erdos396.TopWindow

/-- If fewer than H indices can fail, one of the provided H descending endpoints
has every top site self-dividing. -/
theorem extract_of_count {L M a d H : ℕ}
    (hcap : (failIndices L M H a d).card < H)
    (h : ∀ i<H, (a+d*i).descFactorial M ∣ (a+d*i).centralBinom) :
    ∃ i<H, ∀ j<L, a+d*i-j ∣ (a+d*i-j).centralBinom := by
  classical
  by_contra! hn
  have he : failIndices L M H a d = range H := by
    ext i; constructor
    · exact fun hi => (mem_filter.mp hi).1
    · intro hi
      obtain ⟨j,hj,hno⟩ := hn i (mem_range.mp hi)
      exact mem_filter.mpr ⟨hi,h i (mem_range.mp hi),⟨j,mem_filter.mpr ⟨mem_range.mpr hj,hno⟩⟩⟩
  simp [he] at hcap

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem seven_count : finiteBound 7 (2^16) = 64068 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem nineteen_count : finiteBound 19 (2^32) = 4220741910 := by decide +kernel

theorem seven_of_65536 {a d : ℕ} (ha : 18≤a) (hd : 0<d)
    (h : ∀ i<65536, (a+d*i).descFactorial 18 ∣ (a+d*i).centralBinom) :
    ∃ i<65536, ∀ j<7, a+d*i-j ∣ (a+d*i-j).centralBinom := by
  apply extract_of_count (M:=18) _ h
  have hb := finite_bound (H:=2^16) eighteen_seven ha hd
  rw [seven_count] at hb
  exact hb.trans_lt (by decide)

theorem nineteen_of_4294967296 {a d : ℕ} (ha : 50≤a) (hd : 0<d)
    (h : ∀ i<4294967296, (a+d*i).descFactorial 50 ∣ (a+d*i).centralBinom) :
    ∃ i<4294967296, ∀ j<19, a+d*i-j ∣ (a+d*i-j).centralBinom := by
  apply extract_of_count (M:=50) _ h
  have hb := finite_bound (H:=2^32) fifty_nineteen ha hd
  rw [nineteen_count] at hb
  exact hb.trans_lt (by decide)

end Erdos396.ShortWindow
#print axioms Erdos396.ShortWindow.seven_of_65536
#print axioms Erdos396.ShortWindow.nineteen_of_4294967296
