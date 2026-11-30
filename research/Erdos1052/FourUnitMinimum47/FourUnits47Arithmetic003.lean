import FourUnits47Data

namespace LTSFourUnits
namespace OMA.ElevenFourUnits.Minimum47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g18 : ((G x18 [] ∧ (G x19 [x2] ∧ G x20 [])) ∧ (G x21 [x3] ∧ (G x22 [x20,x18,x15,x13,x17,x16,x21,x19] ∧ G x23 [x1,x0]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
end OMA.ElevenFourUnits.Minimum47

end LTSFourUnits
