import PairClassData

namespace SourcePairClassification

open _root_.OMA
namespace OMA.ElevenGuidedChunks
set_option maxHeartbeats 4000000 in
theorem ok_x216 : check [p_x214,p_x215] p_x216.1 p_x216.2 t_x216 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x217 : check [] p_x217.1 p_x217.2 t_x217 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x218 : check [] p_x218.1 p_x218.2 t_x218 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x219 : check [p_x218] p_x219.1 p_x219.2 t_x219 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x220 : check [p_x217,p_x219] p_x220.1 p_x220.2 t_x220 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x221 : check [p_x212,p_x213,p_x216] p_x221.1 p_x221.2 t_x221 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x222 : check [] p_x222.1 p_x222.2 t_x222 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x223 : check [p_x222,p_x221,p_x220] p_x223.1 p_x223.2 t_x223 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem ok_x224 : check [p_x208,p_x209,p_x223] p_x224.1 p_x224.2 t_x224 = true := by decide +kernel
end OMA.ElevenGuidedChunks

end SourcePairClassification
