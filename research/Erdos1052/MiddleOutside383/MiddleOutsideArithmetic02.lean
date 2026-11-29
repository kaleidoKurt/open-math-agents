import MiddleOutsideData
namespace OMA.ElevenResidual283Trees
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g12 : ((G x12 [] ∧ (G x13 [x12] ∧ G x14 [x11])) ∧ (G x15 [] ∧ (G x16 [] ∧ G x17 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
end OMA.ElevenResidual283Trees
