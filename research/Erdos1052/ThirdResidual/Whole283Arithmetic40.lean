import Whole283Data

namespace LTSMinimum283
namespace OMA.ElevenResidual283Trees
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g240 : ((G x240 [] ∧ (G x241 [x240,x239] ∧ G x242 [x241])) ∧ (G x243 [] ∧ (G x244 [x243] ∧ G x245 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
end OMA.ElevenResidual283Trees

end LTSMinimum283
