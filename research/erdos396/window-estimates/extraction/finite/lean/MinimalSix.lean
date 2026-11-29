import SharpEndpoint
import ActualSix

/-! Sharp endpoint alignment and the three genuine examples together establish
divisibility-minimality at width six. -/
namespace Erdos396.ActualSix

/-- Relative to divisibility, the width-six alignment modulus is minimal:
each proper divisor admits a true endpoint with a failed site. -/
theorem width_six_minimal :
    ¬admitsFailure 4725 ∧ ∀ q : ℕ, q∣4725 → q≠4725 → admitsFailure q := by
  refine ⟨?_,every_proper_divisor_fails⟩
  rintro ⟨n,hn,hw,ha,hf⟩
  have he : SingleEndpoint.sharpModulus 6=4725 := by decide +kernel
  exact hf (SingleEndpoint.sharp_all_sites (by decide) ⟨hn,hw⟩ (he ▸ ha))

end Erdos396.ActualSix
#print axioms Erdos396.ActualSix.width_six_minimal
