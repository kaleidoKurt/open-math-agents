import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3_H2_R3
import ConvexEnergy

/-! A finite ratio-menu criterion for the registered logarithmic four-line hypothesis. -/

namespace ConvexEnergy
open EuclideanGeometry Finset
open scoped Classical

/-- The finite energy estimate supplies the exact registered logarithmic H2 whenever the
indicated exceptional-set and geometric menu hypothesis holds. All marked-pair families may
choose their own set of ratios and their own coloring of their transversal. -/
theorem log_H2_of_small_menus
    (cover : ∀ L : ℕ, 1 ≤ L → ∃ M : ℕ, L ≤ M ∧ ∃ N : ℕ, ∀ T : Finset ℝ²,
      N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
      ∀ r : ℕ, 1 ≤ r → 2^(M*r) ≤ T.card → T.card < 2^(M*(r+1)) →
      ∃ Bad ⊆ T.powersetCard r, T.card*Bad.card^10 ≤ (T.card.choose r)^10 ∧
        ∀ R ∈ T.powersetCard r, R ∉ Bad → ∀ X ⊆ T \ R,
          (∀ v ∈ R, Set.InjOn (fun x : ℝ² => line[ℝ,v,x]) (X : Set ℝ²)) →
          ∀ F ⊆ X.powersetCard 2,
            (∀ e ∈ F, (T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))).card=4 ∧
              T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²)) ⊆ X ∧
              ∀ v ∈ R, ∀ x ∈ e, line[ℝ,v,x] ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
            SmallMenu T X F) :
    OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3_H2_R3.H2 := by
  intro L hL
  obtain ⟨M,hLM,N,hcover⟩ := cover L hL
  refine ⟨M,hLM,N,?_⟩
  intro T hn hcap r hr ha hb
  obtain ⟨Bad,hBad,hcount,hgood⟩ := hcover T hn hcap r hr ha hb
  refine ⟨Bad,hBad,hcount,?_⟩
  intro R hR hRB X hX hinj F hF htrace
  exact small_menu_budget T X F (hX.trans sdiff_subset) hF
    (fun e he => ⟨(htrace e he).1,(htrace e he).2.1⟩)
    (hgood R hR hRB X hX hinj F hF htrace)

/-- info: 'ConvexEnergy.log_H2_of_small_menus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms log_H2_of_small_menus

end ConvexEnergy
