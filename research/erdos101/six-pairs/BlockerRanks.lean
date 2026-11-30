import Mathlib

namespace BlockerRanks

/-- Each differing alternate turn uses a distinct color missing from the path. -/
theorem alternate_turn_budget {Square Color : Type*} [DecidableEq Color]
    (bad : Finset Square) (palette path : Finset Color) (alt : Square → Color)
    (hpath : path ⊆ palette) (hinj : Set.InjOn alt ↑bad)
    (hallowed : ∀ x ∈ bad, alt x ∈ palette)
    (habsent : ∀ x ∈ bad, alt x ∉ path) :
    bad.card + path.card ≤ palette.card := by
  have hsub : bad.image alt ⊆ palette \ path := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_sdiff.mpr ⟨hallowed x hx, habsent x hx⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_sdiff_of_subset hpath] at hc
  have := Finset.card_le_card hpath
  omega

/-- Extending a chain at a vacant cell strictly increases its temporary color. -/
theorem chain_extension {Cell : Type*} [DecidableEq Cell] (chain : Finset Cell)
    (q : Cell) (hq : q ∉ chain) (earlier later : ℕ)
    (he : earlier = chain.card) (hl : (insert q chain).card ≤ later) :
    earlier < later := by
  rw [Finset.card_insert_of_notMem hq] at hl
  omega

/-- A matching to reversed ranks yields the difference identity on physical labels. -/
theorem reversed_label (row col width output : ℤ)
    (hr : output = row+(width+1-col)) :
    row + (-col) = output - (width+1) := by omega

end BlockerRanks

#print axioms BlockerRanks.alternate_turn_budget
#print axioms BlockerRanks.chain_extension
#print axioms BlockerRanks.reversed_label
