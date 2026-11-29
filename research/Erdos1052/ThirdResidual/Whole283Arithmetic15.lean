import Whole283Data

namespace LTSMinimum283
namespace OMA.ElevenResidual283Trees
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g90 : ((G x90 [x81,x79,x80,x82] ∧ (G x91 [x77] ∧ G x92 [x88,x90,x89])) ∧ (G x93 [] ∧ (G x94 [] ∧ G x95 [x94]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
end OMA.ElevenResidual283Trees

end LTSMinimum283
