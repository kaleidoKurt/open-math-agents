import PairClassData

namespace SourcePairClassification

open _root_.OMA
namespace OMA.ElevenGuidedChunks
set_option maxHeartbeats 4000000 in
theorem ok_x24 : check [] p_x24.1 p_x24.2 t_x24 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x25 : check [] p_x25.1 p_x25.2 t_x25 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x26 : check [] p_x26.1 p_x26.2 t_x26 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x27 : check [] p_x27.1 p_x27.2 t_x27 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x28 : check [] p_x28.1 p_x28.2 t_x28 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x29 : check [p_x28] p_x29.1 p_x29.2 t_x29 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x30 : check [] p_x30.1 p_x30.2 t_x30 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x31 : check [p_x29,p_x30] p_x31.1 p_x31.2 t_x31 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x32 : check [] p_x32.1 p_x32.2 t_x32 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x33 : check [] p_x33.1 p_x33.2 t_x33 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x34 : check [] p_x34.1 p_x34.2 t_x34 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x35 : check [p_x32] p_x35.1 p_x35.2 t_x35 = true := by decide +kernel
end OMA.ElevenGuidedChunks

end SourcePairClassification
