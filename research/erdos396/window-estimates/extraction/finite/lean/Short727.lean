import ShortExtraction
import Progression727

/-! The quantitative form of the ordinary progression equivalence for the exact catalogue
statement. The equivalence of Erdős 727 to arbitrarily long consecutive self-dividing
runs is the earlier Aligned727 theorem, using GlobalARB's reduction #52970. -/
namespace Erdos396.ShortWindow
open Erdos396.TopWindow Erdos396.Progression

/-- One finite progression at each selected width is equivalent to the exact
catalogue conjecture. Both the progression's location and its positive step are free. -/
theorem erdos727_iff_quasipolynomial_for_width (W : ℕ→ℕ)
    (hw : ∀ L, Width L (W L)) :
    (type_of% @Erdos727.erdos_727) ↔
      ∀ L : ℕ, ∃ a d : ℕ, 0<d ∧ ∀ i < sufficientLength L,
        W L ≤ a+d*i ∧ (a+d*i).descFactorial (W L) ∣ (a+d*i).centralBinom := by
  constructor
  · intro h L
    obtain ⟨V,hV,hc⟩ := (progressions_of_erdos727 h) (W L)
    obtain ⟨a,d,hd,hP⟩ := hc (sufficientLength L)
    exact ⟨a,d,hd,fun i hi => descending_mono hV (hP i hi)⟩
  · intro h
    apply Erdos727.Aligned.erdos727_iff_governor_runs.mpr
    intro L
    obtain ⟨a,d,hd,hP⟩ := h L
    obtain ⟨i,hi,hg⟩ := extract_quasipolynomial (hw L) hd le_rfl hP
    let n := a+d*i
    have hn : L≤n := (hw L).1.trans (hP i hi).1
    refine ⟨n-L,?_⟩
    intro j hj
    have he : n-(L-1-j)=n-L+j+1 := by omega
    simpa only [←he] using hg (L-1-j) (by omega)

/-- A closed-form linear width and a single quasi-polynomial progression length. -/
theorem erdos727_iff_quasipolynomial :
    (type_of% @Erdos727.erdos_727) ↔
      ∀ L : ℕ, ∃ a d : ℕ, 0<d ∧ ∀ i < (2*L+1)^(12*(Nat.log 2 (2*L+1)+1)),
        3*L-2 ≤ a+d*i ∧ (a+d*i).descFactorial (3*L-2) ∣ (a+d*i).centralBinom :=
  erdos727_iff_quasipolynomial_for_width _ (fun L => triple_width L _ le_rfl)

end Erdos396.ShortWindow
#print axioms Erdos396.ShortWindow.erdos727_iff_quasipolynomial_for_width
#print axioms Erdos396.ShortWindow.erdos727_iff_quasipolynomial
