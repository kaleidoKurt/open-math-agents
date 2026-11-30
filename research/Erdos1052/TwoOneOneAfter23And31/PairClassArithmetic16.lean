import PairClassData

namespace SourcePairClassification

open _root_.OMA
namespace OMA.ElevenGuidedChunks
set_option maxHeartbeats 4000000 in
theorem ok_x192 : check [] p_x192.1 p_x192.2 t_x192 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x193 : check [p_x191,p_x192] p_x193.1 p_x193.2 t_x193 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x194 : check [] p_x194.1 p_x194.2 t_x194 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x195 : check [p_x194] p_x195.1 p_x195.2 t_x195 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x196 : check [] p_x196.1 p_x196.2 t_x196 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x197 : check [p_x196] p_x197.1 p_x197.2 t_x197 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x198 : check [] p_x198.1 p_x198.2 t_x198 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x199 : check [] p_x199.1 p_x199.2 t_x199 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x200 : check [] p_x200.1 p_x200.2 t_x200 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x201 : check [p_x198,p_x199,p_x200] p_x201.1 p_x201.2 t_x201 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x202 : check [p_x201] p_x202.1 p_x202.2 t_x202 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x203 : check [] p_x203.1 p_x203.2 t_x203 = true := by decide +kernel
end OMA.ElevenGuidedChunks

end SourcePairClassification
