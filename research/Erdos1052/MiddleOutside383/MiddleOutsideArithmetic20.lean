import MiddleOutsideData
namespace OMA.ElevenResidual283Trees
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g120 : ((G x120 [] ∧ (G x121 [] ∧ G x122 [])) ∧ (G x123 [] ∧ (G x124 [x122] ∧ G x125 [x124,x123]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
end OMA.ElevenResidual283Trees
