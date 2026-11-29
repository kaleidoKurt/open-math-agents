import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1_H2_R1
import SeededAfter58665
import Aligned727

/-! Consequences of the exact remaining counting hypothesis of reduction #61614.

The uniform loss in #68912 is named `OMA.fixedCutoffLoss` in these replay
modules. The width-18 starting witness is Salofe's #58665. Aligned727
contains the complete proof relating self-dividing runs to the catalogue's
factorial-square conjecture, using GlobalARB's and mattdorman's reductions.
-/

namespace Erdos396.Population
open Finset Erdos396.Seeded Erdos396.After58665
open scoped Classical

abbrev Registered := OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1_H2_R1.H2

/-- The registered count is equivalent to the seeded large-prime density assertion. -/
theorem registered_iff_seeded : Registered ↔ SeededH2 := by
  constructor
  · exact OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1_H2_R1.main OMA.fixedCutoffLoss
  · intro hs k hk _
    obtain ⟨d, hd, hcount⟩ := registered_seeded_iff_selfRuns.mp hs (k+2) (by omega)
    refine ⟨d, hd, ?_⟩
    intro R M
    obtain ⟨N, hN, hcard⟩ := hcount M
    refine ⟨R, le_rfl, N, hN, hcard.trans (Nat.mul_le_mul_left d (card_le_card ?_))⟩
    intro a ha
    obtain ⟨haN, ha⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨haN, fun i hi p _ hdiv _ => hdiv.trans (ha i hi)⟩

/-- The precise additional strength imposed by the registered count. -/
theorem registered_iff_positive_squares : Registered ↔ ∀ L ≥ 19, Upper
    (fun a => (a+L).factorial^2 ∣ (2*a).factorial) :=
  registered_iff_seeded.trans registered_seeded_iff_factorial

/- Positive upper density gives at least one witness. -/
private theorem witness_of_upper {P : ℕ → Prop} (h : Upper P) : ∃ a, P a := by
  classical
  obtain ⟨d, _, hcount⟩ := h
  obtain ⟨N, hN, hcard⟩ := hcount 1
  have hpos := pos_of_mul_pos_right (lt_of_lt_of_le (by omega : 0 < N) hcard) (Nat.zero_le d)
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  exact ⟨a, (mem_filter.mp ha).2⟩

/-- The one unsolved registered counting step would settle both original conjectures. -/
theorem registered_implies_both (h : Registered) :
    (type_of% @Erdos396.erdos_396) ∧ (type_of% @Erdos727.erdos_727) := by
  refine ⟨seeded_implies_original (registered_iff_seeded.mp h),
    Erdos727.Aligned.erdos727_iff_one_each_width.mpr ?_⟩
  intro L
  obtain ⟨a, ha⟩ := witness_of_upper (registered_iff_positive_squares.mp h (L+19) (by omega))
  exact ⟨a, Erdos727.Aligned.subwindow (le_refl a) (by omega) ha⟩

end Erdos396.Population

#print axioms Erdos396.Population.registered_iff_seeded
#print axioms Erdos396.Population.registered_iff_positive_squares
#print axioms Erdos396.Population.registered_implies_both
