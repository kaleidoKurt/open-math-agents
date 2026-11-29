import Whole283Data

namespace LTSMinimum283
namespace OMA.ElevenResidual283Trees
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g60 : ((G x60 [x54,x52] ∧ (G x61 [x57,x56] ∧ G x62 [])) ∧ (G x63 [x49] ∧ (G x64 [x62,x61,x59,x60,x58] ∧ G x65 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
end OMA.ElevenResidual283Trees

end LTSMinimum283
