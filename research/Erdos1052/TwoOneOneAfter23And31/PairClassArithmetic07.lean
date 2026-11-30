import PairClassData

namespace SourcePairClassification

open _root_.OMA
namespace OMA.ElevenGuidedChunks
set_option maxHeartbeats 4000000 in
theorem ok_x84 : check [p_x82] p_x84.1 p_x84.2 t_x84 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x85 : check [p_x83,p_x84] p_x85.1 p_x85.2 t_x85 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x86 : check [] p_x86.1 p_x86.2 t_x86 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x87 : check [] p_x87.1 p_x87.2 t_x87 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x88 : check [] p_x88.1 p_x88.2 t_x88 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x89 : check [p_x86] p_x89.1 p_x89.2 t_x89 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x90 : check [p_x89,p_x88,p_x87] p_x90.1 p_x90.2 t_x90 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x91 : check [] p_x91.1 p_x91.2 t_x91 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x92 : check [p_x91,p_x90] p_x92.1 p_x92.2 t_x92 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x93 : check [] p_x93.1 p_x93.2 t_x93 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x94 : check [p_x93] p_x94.1 p_x94.2 t_x94 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x95 : check [p_x94] p_x95.1 p_x95.2 t_x95 = true := by decide +kernel
end OMA.ElevenGuidedChunks

end SourcePairClassification
