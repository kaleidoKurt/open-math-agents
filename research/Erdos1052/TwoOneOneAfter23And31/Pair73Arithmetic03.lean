import Pair73Data

namespace LTSPair73
namespace OMA.ElevenResidual283Trees
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g18 : ((G x18 [] ∧ (G x19 [] ∧ G x20 [])) ∧ (G x21 [] ∧ (G x22 [x20,x19,x21] ∧ G x23 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
end OMA.ElevenResidual283Trees

end LTSPair73
