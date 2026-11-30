import FourUnits47Data

namespace LTSFourUnits
namespace OMA.ElevenFourUnits.Minimum47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g102 : ((G x102 [] ∧ (G x103 [] ∧ G x104 [x97,x96])) ∧ (G x105 [x102,x101] ∧ (G x106 [x105,x103,x104] ∧ G x107 [x84]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
end OMA.ElevenFourUnits.Minimum47

end LTSFourUnits
