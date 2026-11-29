import Progression727
import EndpointCover

/-! The arbitrary-step progression criterion with the arithmetic covering input discharged. -/
namespace Erdos396.Progression

theorem bounded_cover_input : BoundedCoverInput := by
  intro L hL
  obtain ⟨M,T,hM,hh⟩ := finite_carry_cover L hL
  exact ⟨M,T,hM,fun n hn => hh n hn.1 hn.2⟩

/-- Every AP has a full index class where each descending endpoint contains a true run. -/
theorem uniform_run_subprogression (L : ℕ) (hL : 0 < L) :
    ∃ M ≥ L, ∃ Q > 0, ∀ a d : ℕ, 0 < d → ∃ u < Q, ∀ s : ℕ,
      Descending M (a+d*(u+Q*s)) → HasRunIn (a+d*(u+Q*s)) M L :=
  uniform_run_subprogression_of_cover bounded_cover_input L hL

/-- The exact catalogue proposition is equivalent to arbitrary-length arithmetic
progressions of descending endpoints at cofinally many fixed widths. -/
theorem erdos727_iff_descending_progressions :
    (type_of% @Erdos727.erdos_727) ↔ ∀ K : ℕ, ∃ W ≥ K, ∀ H : ℕ, ∃ a d : ℕ,
        0 < d ∧ ∀ i < H, W ≤ a+d*i ∧ (a+d*i).descFactorial W ∣ (a+d*i).centralBinom :=
  erdos727_iff_progressions bounded_cover_input

end Erdos396.Progression
#print axioms Erdos396.Progression.bounded_cover_input
#print axioms Erdos396.Progression.erdos727_iff_descending_progressions
#print axioms Erdos396.Progression.uniform_run_subprogression
