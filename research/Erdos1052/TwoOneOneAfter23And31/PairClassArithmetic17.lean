import PairClassData

namespace SourcePairClassification

open _root_.OMA
namespace OMA.ElevenGuidedChunks
set_option maxHeartbeats 4000000 in
theorem ok_x204 : check [] p_x204.1 p_x204.2 t_x204 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x205 : check [p_x203,p_x204] p_x205.1 p_x205.2 t_x205 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x206 : check [p_x202,p_x205] p_x206.1 p_x206.2 t_x206 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x207 : check [] p_x207.1 p_x207.2 t_x207 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x208 : check [p_x193] p_x208.1 p_x208.2 t_x208 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x209 : check [p_x207,p_x195,p_x197,p_x206] p_x209.1 p_x209.2 t_x209 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x210 : check [] p_x210.1 p_x210.2 t_x210 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x211 : check [p_x210] p_x211.1 p_x211.2 t_x211 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x212 : check [p_x211] p_x212.1 p_x212.2 t_x212 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x213 : check [] p_x213.1 p_x213.2 t_x213 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x214 : check [] p_x214.1 p_x214.2 t_x214 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x215 : check [] p_x215.1 p_x215.2 t_x215 = true := by decide +kernel
end OMA.ElevenGuidedChunks

end SourcePairClassification
