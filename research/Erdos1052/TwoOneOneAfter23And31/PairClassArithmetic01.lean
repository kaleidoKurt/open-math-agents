import PairClassData

namespace SourcePairClassification

open _root_.OMA
namespace OMA.ElevenGuidedChunks
set_option maxHeartbeats 4000000 in
theorem ok_x12 : check [p_x11] p_x12.1 p_x12.2 t_x12 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x13 : check [] p_x13.1 p_x13.2 t_x13 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x14 : check [p_x13] p_x14.1 p_x14.2 t_x14 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x15 : check [p_x14] p_x15.1 p_x15.2 t_x15 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x16 : check [] p_x16.1 p_x16.2 t_x16 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x17 : check [] p_x17.1 p_x17.2 t_x17 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x18 : check [p_x17,p_x16] p_x18.1 p_x18.2 t_x18 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x19 : check [p_x15] p_x19.1 p_x19.2 t_x19 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x20 : check [p_x12] p_x20.1 p_x20.2 t_x20 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x21 : check [] p_x21.1 p_x21.2 t_x21 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x22 : check [p_x18] p_x22.1 p_x22.2 t_x22 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x23 : check [] p_x23.1 p_x23.2 t_x23 = true := by decide +kernel
end OMA.ElevenGuidedChunks

end SourcePairClassification
