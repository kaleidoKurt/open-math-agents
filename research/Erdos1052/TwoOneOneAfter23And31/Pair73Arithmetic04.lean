import Pair73Data

namespace LTSPair73
namespace OMA.ElevenResidual283Trees
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g24 : ((G x24 [x23] ∧ (G x25 [] ∧ G x26 [x25,x24])) ∧ (G x27 [] ∧ (G x28 [] ∧ G x29 [x28]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
end OMA.ElevenResidual283Trees

end LTSPair73
