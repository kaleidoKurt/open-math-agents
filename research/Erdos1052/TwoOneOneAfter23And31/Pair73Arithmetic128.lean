import Pair73Data

namespace LTSPair73
namespace OMA.ElevenResidual283Trees
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g768 : ((G x768 [] ∧ (G x769 [] ∧ G x770 [x769])) ∧ (G x771 [] ∧ (G x772 [x770] ∧ G x773 [x772,x771]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
end OMA.ElevenResidual283Trees

end LTSPair73
