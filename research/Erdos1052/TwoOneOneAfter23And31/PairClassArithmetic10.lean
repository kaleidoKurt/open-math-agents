import PairClassData

namespace SourcePairClassification

open _root_.OMA
namespace OMA.ElevenGuidedChunks
set_option maxHeartbeats 4000000 in
theorem ok_x120 : check [] p_x120.1 p_x120.2 t_x120 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x121 : check [p_x119,p_x120] p_x121.1 p_x121.2 t_x121 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x122 : check [] p_x122.1 p_x122.2 t_x122 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x123 : check [] p_x123.1 p_x123.2 t_x123 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x124 : check [p_x122] p_x124.1 p_x124.2 t_x124 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x125 : check [p_x121] p_x125.1 p_x125.2 t_x125 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x126 : check [p_x123] p_x126.1 p_x126.2 t_x126 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x127 : check [p_x125,p_x124,p_x126] p_x127.1 p_x127.2 t_x127 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x128 : check [] p_x128.1 p_x128.2 t_x128 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x129 : check [] p_x129.1 p_x129.2 t_x129 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x130 : check [] p_x130.1 p_x130.2 t_x130 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x131 : check [p_x129,p_x130,p_x127,p_x128] p_x131.1 p_x131.2 t_x131 = true := by decide +kernel
end OMA.ElevenGuidedChunks

end SourcePairClassification
