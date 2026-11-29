import TopBounds
import ProgressionCriterion

/-! A single explicitly bounded progression at each width characterizes Erdős 727. -/
namespace Erdos396.FiniteCriterion
open Erdos396.Progression

def Supply (width : ℕ → ℕ) : Prop :=
  ∀ L : ℕ, ∃ a d : ℕ, 0 < d ∧ ∀ i < TopWindow.period L,
    Descending (width L) (a + d*i)

theorem original_iff_supply (width : ℕ → ℕ)
    (hw : ∀ L, TopWindow.Width L (width L)) :
    (type_of% @Erdos727.erdos_727) ↔ Supply width := by
  constructor
  · intro h L
    obtain ⟨W,hW,hprog⟩ := progressions_of_erdos727 h (width L)
    obtain ⟨a,d,hd,hh⟩ := hprog (TopWindow.period L)
    exact ⟨a,d,hd,fun i hi => descending_mono hW (hh i hi)⟩
  · intro h
    apply Erdos727.Aligned.erdos727_iff_governor_runs.mpr
    intro L
    obtain ⟨a,d,hd,hh⟩ := h L
    obtain ⟨u,hu,run⟩ := TopWindow.extract_top hd (hw L) hh
    let n := a+d*u
    have hn : L ≤ n := (hw L).1.trans (hh u hu).1
    refine ⟨n-L,?_⟩
    intro i hi
    have heq : n-L+i+1 = a+d*u-(L-1-i) := by dsimp [n] at *; omega
    rw [heq]
    exact run (L-1-i) (by omega)

theorem original_iff_one_finite_progression :
    (type_of% @Erdos727.erdos_727) ↔ Supply (fun L => 3*L-2) :=
  original_iff_supply _ (fun L => TopWindow.triple_width L _ le_rfl)

end Erdos396.FiniteCriterion
#print axioms Erdos396.FiniteCriterion.original_iff_supply
#print axioms Erdos396.FiniteCriterion.original_iff_one_finite_progression
