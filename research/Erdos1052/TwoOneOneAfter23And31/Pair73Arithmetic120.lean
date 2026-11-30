import Pair73Data

namespace LTSPair73
namespace OMA.ElevenResidual283Trees
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g720 : ((G x720 [] ∧ (G x721 [] ∧ G x722 [x721])) ∧ (G x723 [x717,x719,x718] ∧ (G x724 [x722,x720,x723] ∧ G x725 [x714]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
end OMA.ElevenResidual283Trees

end LTSPair73
