import Whole283Data

namespace LTSMinimum283
namespace OMA.ElevenResidual283Trees
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g120 : ((G x120 [x119] ∧ (G x121 [x118] ∧ G x122 [x116,x117])) ∧ (G x123 [] ∧ (G x124 [] ∧ G x125 [x124]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
end OMA.ElevenResidual283Trees

end LTSMinimum283
