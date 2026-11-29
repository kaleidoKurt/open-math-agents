import Erdos1052ElevenCensus

/-! Two exact checks of the sieve and a resulting remaining-weight comparison. -/
namespace OMA.Eleven31Divergence
open OMA.ElevenCensusReplay

theorem sieve_witnesses :
    49141=157*313 ∧ 226801=337*673 ∧
    excludesComposite 49141=false ∧ excludesComposite 226801=false := by decide +kernel

def witness : Node :=
  ⟨[151,751,991,2437,16381,131071],[],151121485677290463253769,78,131072⟩

def prunes (xs : List ℕ) (first : ℕ) : Bool :=
  let v := cap xs witness first (ceiling witness)
  decide (2^witness.twos*v.numerator*(threshold+1) <
    witness.denominator*v.denominator*(2*threshold))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem witness_decisions :
    floor witness=131072 ∧ ceiling witness=419913 ∧
    choices false witness (floor witness) (ceiling witness)=[226801,299281] ∧
    prunes [226801,299281] 226801=false ∧ prunes [299281] 299281=true := by decide +kernel

#print axioms sieve_witnesses
#print axioms witness_decisions
end OMA.Eleven31Divergence
