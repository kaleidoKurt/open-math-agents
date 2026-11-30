import PairClassData

namespace SourcePairClassification

open _root_.OMA
namespace OMA.ElevenGuidedChunks
set_option maxHeartbeats 4000000 in
theorem ok_x0 : check [] p_x0.1 p_x0.2 t_x0 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x1 : check [p_x0] p_x1.1 p_x1.2 t_x1 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x2 : check [] p_x2.1 p_x2.2 t_x2 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x3 : check [p_x2,p_x1] p_x3.1 p_x3.2 t_x3 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x4 : check [p_x3] p_x4.1 p_x4.2 t_x4 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x5 : check [] p_x5.1 p_x5.2 t_x5 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x6 : check [] p_x6.1 p_x6.2 t_x6 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x7 : check [] p_x7.1 p_x7.2 t_x7 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x8 : check [] p_x8.1 p_x8.2 t_x8 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x9 : check [p_x8,p_x4,p_x5,p_x6,p_x7] p_x9.1 p_x9.2 t_x9 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x10 : check [] p_x10.1 p_x10.2 t_x10 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x11 : check [p_x10] p_x11.1 p_x11.2 t_x11 = true := by decide +kernel
end OMA.ElevenGuidedChunks

end SourcePairClassification
