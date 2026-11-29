import FirstTerminalData
namespace OMA.ElevenResidual283Trees
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g0 : ((G x0 [] ∧ (G x1 [x0] ∧ G x2 [])) ∧ (G x3 [] ∧ (G x4 [x3] ∧ G x5 [x4,x2]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
end OMA.ElevenResidual283Trees
