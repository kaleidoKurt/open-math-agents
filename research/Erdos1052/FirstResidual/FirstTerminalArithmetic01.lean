import FirstTerminalData
namespace OMA.ElevenResidual283Trees
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g6 : ((G x6 [] ∧ (G x7 [x5,x6] ∧ G x8 [])) ∧ (G x9 [] ∧ (G x10 [x9] ∧ G x11 [x10]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
end OMA.ElevenResidual283Trees
