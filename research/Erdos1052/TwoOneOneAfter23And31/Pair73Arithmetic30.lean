import Pair73Data

namespace LTSPair73
namespace OMA.ElevenResidual283Trees
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g180 : ((G x180 [] ∧ (G x181 [] ∧ G x182 [])) ∧ (G x183 [x182] ∧ (G x184 [x183] ∧ G x185 [x184]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
end OMA.ElevenResidual283Trees

end LTSPair73
