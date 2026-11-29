import Whole283Data

namespace LTSMinimum283
namespace OMA.ElevenResidual283Trees
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g42 : ((G x42 [x41] ∧ (G x43 [x42] ∧ G x44 [])) ∧ (G x45 [x43,x44] ∧ (G x46 [] ∧ G x47 [x39]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
end OMA.ElevenResidual283Trees

end LTSMinimum283
