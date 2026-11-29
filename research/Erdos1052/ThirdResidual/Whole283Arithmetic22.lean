import Whole283Data

namespace LTSMinimum283
namespace OMA.ElevenResidual283Trees
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g132 : ((G x132 [] ∧ (G x133 [x132] ∧ G x134 [])) ∧ (G x135 [x134] ∧ (G x136 [x131] ∧ G x137 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
end OMA.ElevenResidual283Trees

end LTSMinimum283
