import FourUnits47Data

namespace LTSFourUnits
namespace OMA.ElevenFourUnits.Minimum47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g132 : ((G x132 [x131,x130] ∧ (G x133 [] ∧ G x134 [])) ∧ (G x135 [] ∧ (G x136 [x133,x134] ∧ G x137 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
end OMA.ElevenFourUnits.Minimum47

end LTSFourUnits
