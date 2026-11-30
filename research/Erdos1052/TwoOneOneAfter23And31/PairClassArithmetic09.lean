import PairClassData

namespace SourcePairClassification

open _root_.OMA
namespace OMA.ElevenGuidedChunks
set_option maxHeartbeats 4000000 in
theorem ok_x108 : check [] p_x108.1 p_x108.2 t_x108 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x109 : check [] p_x109.1 p_x109.2 t_x109 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x110 : check [p_x109] p_x110.1 p_x110.2 t_x110 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x111 : check [] p_x111.1 p_x111.2 t_x111 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x112 : check [] p_x112.1 p_x112.2 t_x112 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x113 : check [p_x112,p_x111] p_x113.1 p_x113.2 t_x113 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x114 : check [] p_x114.1 p_x114.2 t_x114 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x115 : check [] p_x115.1 p_x115.2 t_x115 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x116 : check [] p_x116.1 p_x116.2 t_x116 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x117 : check [p_x115] p_x117.1 p_x117.2 t_x117 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x118 : check [] p_x118.1 p_x118.2 t_x118 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x119 : check [] p_x119.1 p_x119.2 t_x119 = true := by decide +kernel
end OMA.ElevenGuidedChunks

end SourcePairClassification
