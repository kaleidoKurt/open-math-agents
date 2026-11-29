import CoreTransplant
import CoreRatio

/-! Graham's squarefree-core classification, in the event formalization by
@adammcarter, is used through the checked fixed-core tripling corollary.
https://www.fq.math.ca/Scanned/27-4/graham.pdf
-/
namespace CoreTransplant
open CorePair

/-- No ordinary neutral layer of any nontrivial odd multiplier starts at six,
including layers considered at an entirely different repeated odd core. -/
theorem no_neutral_six {f : ℕ} {T : Finset ℕ} (of : Odd f) (large : 1<f)
    (pr : Valid T) : ¬Neutral 6 f T := by
  intro eq
  have known := (classification 60 87360).mpr ⟨rfl,rfl⟩
  have small : ∀p∈(87360:ℕ).primeFactors,p≤2^6 := by decide +kernel
  have fresh := fresh_of_small_factors (by decide : (87360:ℕ) ≠ 0) small of pr eq
  let m := 2^(6*(f-1))*87360*down T
  obtain ⟨hm,mc,ma⟩ := transplant_odd known.2.1
    (by decide +kernel : (87360:ℕ).factorization 2=6) (by decide) of pr fresh eq
  change Erdos1052.IsUnitaryPerfect m at hm
  change core m=core 87360 at mc
  change m.factorization 2=6*f at ma
  have e : m.factorization 2=3*(60:ℕ).factorization 2*f := by
    rw [ma,show (60:ℕ).factorization 2=2 by decide +kernel]
  have one := (CoreRatio.triple_multiple known.1 hm (known.2.2.1.trans mc.symm) e of).2.2
  omega

end CoreTransplant
#print axioms CoreTransplant.no_neutral_six
