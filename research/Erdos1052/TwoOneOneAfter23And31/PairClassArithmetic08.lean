import PairClassData

namespace SourcePairClassification

open _root_.OMA
namespace OMA.ElevenGuidedChunks
set_option maxHeartbeats 4000000 in
theorem ok_x96 : check [] p_x96.1 p_x96.2 t_x96 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x97 : check [] p_x97.1 p_x97.2 t_x97 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x98 : check [p_x96,p_x97] p_x98.1 p_x98.2 t_x98 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x99 : check [] p_x99.1 p_x99.2 t_x99 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x100 : check [p_x98,p_x99] p_x100.1 p_x100.2 t_x100 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x101 : check [p_x95] p_x101.1 p_x101.2 t_x101 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x102 : check [p_x92] p_x102.1 p_x102.2 t_x102 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x103 : check [] p_x103.1 p_x103.2 t_x103 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x104 : check [] p_x104.1 p_x104.2 t_x104 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x105 : check [p_x104] p_x105.1 p_x105.2 t_x105 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x106 : check [] p_x106.1 p_x106.2 t_x106 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x107 : check [] p_x107.1 p_x107.2 t_x107 = true := by decide +kernel
end OMA.ElevenGuidedChunks

end SourcePairClassification
