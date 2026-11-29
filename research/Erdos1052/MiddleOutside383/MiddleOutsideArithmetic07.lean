import MiddleOutsideData
namespace OMA.ElevenResidual283Trees
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g42 : ((G x42 [] ∧ (G x43 [x42] ∧ G x44 [x40])) ∧ (G x45 [x41] ∧ (G x46 [x43] ∧ G x47 [x46,x45,x44]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
end OMA.ElevenResidual283Trees
