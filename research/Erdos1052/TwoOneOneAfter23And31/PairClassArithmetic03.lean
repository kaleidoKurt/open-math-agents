import PairClassData

namespace SourcePairClassification

open _root_.OMA
namespace OMA.ElevenGuidedChunks
set_option maxHeartbeats 4000000 in
theorem ok_x36 : check [] p_x36.1 p_x36.2 t_x36 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x37 : check [] p_x37.1 p_x37.2 t_x37 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x38 : check [p_x36] p_x38.1 p_x38.2 t_x38 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x39 : check [] p_x39.1 p_x39.2 t_x39 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x40 : check [p_x38,p_x37] p_x40.1 p_x40.2 t_x40 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x41 : check [p_x31] p_x41.1 p_x41.2 t_x41 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x42 : check [p_x40,p_x39] p_x42.1 p_x42.2 t_x42 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x43 : check [p_x33,p_x35,p_x34] p_x43.1 p_x43.2 t_x43 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x44 : check [p_x25,p_x27,p_x26] p_x44.1 p_x44.2 t_x44 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x45 : check [] p_x45.1 p_x45.2 t_x45 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x46 : check [p_x41,p_x43,p_x42] p_x46.1 p_x46.2 t_x46 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x47 : check [p_x24,p_x23] p_x47.1 p_x47.2 t_x47 = true := by decide +kernel
end OMA.ElevenGuidedChunks

end SourcePairClassification
