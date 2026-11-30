import PairClassData

namespace SourcePairClassification

open _root_.OMA
namespace OMA.ElevenGuidedChunks
set_option maxHeartbeats 4000000 in
theorem ok_x60 : check [] p_x60.1 p_x60.2 t_x60 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x61 : check [] p_x61.1 p_x61.2 t_x61 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x62 : check [p_x60] p_x62.1 p_x62.2 t_x62 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x63 : check [p_x61,p_x62] p_x63.1 p_x63.2 t_x63 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x64 : check [] p_x64.1 p_x64.2 t_x64 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x65 : check [] p_x65.1 p_x65.2 t_x65 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x66 : check [p_x64,p_x63] p_x66.1 p_x66.2 t_x66 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x67 : check [] p_x67.1 p_x67.2 t_x67 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x68 : check [p_x67] p_x68.1 p_x68.2 t_x68 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x69 : check [p_x66,p_x65,p_x68] p_x69.1 p_x69.2 t_x69 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x70 : check [] p_x70.1 p_x70.2 t_x70 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x71 : check [p_x70] p_x71.1 p_x71.2 t_x71 = true := by decide +kernel
end OMA.ElevenGuidedChunks

end SourcePairClassification
