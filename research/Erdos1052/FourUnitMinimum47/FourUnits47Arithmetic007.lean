import FourUnits47Data

namespace LTSFourUnits
namespace OMA.ElevenFourUnits.Minimum47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g42 : ((G x42 [x36,x37] ∧ (G x43 [x40,x39] ∧ G x44 [])) ∧ (G x45 [] ∧ (G x46 [x45] ∧ G x47 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
end OMA.ElevenFourUnits.Minimum47

end LTSFourUnits
