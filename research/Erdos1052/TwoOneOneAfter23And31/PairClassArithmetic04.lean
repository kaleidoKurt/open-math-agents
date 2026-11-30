import PairClassData

namespace SourcePairClassification

open _root_.OMA
namespace OMA.ElevenGuidedChunks
set_option maxHeartbeats 4000000 in
theorem ok_x48 : check [] p_x48.1 p_x48.2 t_x48 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x49 : check [p_x48] p_x49.1 p_x49.2 t_x49 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x50 : check [] p_x50.1 p_x50.2 t_x50 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x51 : check [p_x50] p_x51.1 p_x51.2 t_x51 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x52 : check [] p_x52.1 p_x52.2 t_x52 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x53 : check [p_x51] p_x53.1 p_x53.2 t_x53 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x54 : check [p_x49] p_x54.1 p_x54.2 t_x54 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x55 : check [p_x52,p_x53] p_x55.1 p_x55.2 t_x55 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x56 : check [] p_x56.1 p_x56.2 t_x56 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x57 : check [] p_x57.1 p_x57.2 t_x57 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x58 : check [p_x57] p_x58.1 p_x58.2 t_x58 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x59 : check [p_x56,p_x54,p_x55] p_x59.1 p_x59.2 t_x59 = true := by decide +kernel
end OMA.ElevenGuidedChunks

end SourcePairClassification
