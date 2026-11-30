import FourUnits47Data

namespace LTSFourUnits
namespace OMA.ElevenFourUnits.Minimum47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem g198 : ((G x198 [] ∧ (G x199 [] ∧ G x200 [x199,x198])) ∧ (G x201 [x200] ∧ (G x202 [] ∧ G x203 [x202]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
end OMA.ElevenFourUnits.Minimum47

end LTSFourUnits
