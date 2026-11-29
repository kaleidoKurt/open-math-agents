import MiddleOutsideData
namespace OMA.ElevenResidual283Trees
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g210 : ((G x210 [] ∧ (G x211 [] ∧ G x212 [x210])) ∧ (G x213 [x211,x212] ∧ (G x214 [x213] ∧ G x215 [x214]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
end OMA.ElevenResidual283Trees
