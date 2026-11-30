import PairClassData

namespace SourcePairClassification

open _root_.OMA
namespace OMA.ElevenGuidedChunks
set_option maxHeartbeats 4000000 in
theorem ok_x72 : check [] p_x72.1 p_x72.2 t_x72 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x73 : check [p_x72,p_x71] p_x73.1 p_x73.2 t_x73 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x74 : check [] p_x74.1 p_x74.2 t_x74 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x75 : check [] p_x75.1 p_x75.2 t_x75 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x76 : check [p_x69] p_x76.1 p_x76.2 t_x76 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x77 : check [] p_x77.1 p_x77.2 t_x77 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x78 : check [] p_x78.1 p_x78.2 t_x78 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x79 : check [] p_x79.1 p_x79.2 t_x79 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x80 : check [p_x79] p_x80.1 p_x80.2 t_x80 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x81 : check [p_x78,p_x77] p_x81.1 p_x81.2 t_x81 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x82 : check [] p_x82.1 p_x82.2 t_x82 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x83 : check [p_x81,p_x80] p_x83.1 p_x83.2 t_x83 = true := by decide +kernel
end OMA.ElevenGuidedChunks

end SourcePairClassification
