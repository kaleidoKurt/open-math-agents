import AllSixCriterion

/-! Count external witnesses on a single carrier using the actual ambient joins.
The sharp construction attaining the triple-free bound is separate. -/
namespace DisjointPools
open Finset EuclideanGeometry ProjectivePruning AmbientSix
open scoped Classical
noncomputable section

def off (T : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :=
  T.filter fun z => z ∉ L

def seen (T : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) (z : ℝ²) :=
  (trace T L).filter fun x => line[ℝ,x,z] ∈ linesWithPointsFor 4 (T : Set ℝ²)

def pool (T : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) (e : Finset ℝ²) :=
  (off T L).filter fun z => e ⊆ seen T L z

/-- The points outside the carrier that see at least three of its marks. -/
def triplePoints (T : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :=
  (off T L).filter fun z => 3 ≤ (seen T L z).card

theorem pool_pair {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} {x y : ℝ²}
    (hx : x ∈ trace T L) (hy : y ∈ trace T L) :
    pool T L {x,y} = external T L x y := by
  ext z
  have hpair : ({x,y} : Finset ℝ²) ⊆ seen T L z ↔
      x ∈ seen T L z ∧ y ∈ seen T L z := by
    constructor
    · intro h
      exact ⟨h (by simp), h (by simp)⟩
    · rintro ⟨h,k⟩ p hp
      rcases (show p = x ∨ p = y by simpa using hp) with rfl | rfl <;> assumption
  simp only [pool, external, mem_filter, hpair]
  simp [off, seen, mem_filter, hx, hy, and_assoc]

private theorem trace_four {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ four T) : (trace T L).card = 4 := by
  have he : (↑(trace T L) : Set ℝ²) = (L : Set ℝ²) ∩ (T : Set ℝ²) := by
    ext x
    simp [trace, and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact (mem_four.mp hL).2

private theorem partition (T : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :
    (trace T L).card + (off T L).card = T.card :=
  T.card_filter_add_card_filter_not fun z => z ∈ L

/-- Each point seeing d native marks occurs in exactly d.choose 2 pair pools. -/
theorem pair_sum (T : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :
    (∑ e ∈ (trace T L).powersetCard 2, (pool T L e).card) =
      ∑ z ∈ off T L, (seen T L z).card.choose 2 := by
  simp only [pool, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [← card_filter]
  have he : ((trace T L).powersetCard 2).filter (fun e => e ⊆ seen T L z) =
      (seen T L z).powersetCard 2 := by
    ext e
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,
      fun h => ⟨⟨h.1.trans (filter_subset ..),h.2⟩,h.1⟩⟩
  rw [he, card_powersetCard]

private theorem choose_bound (d : ℕ) (h : d ≤ 4) :
    d.choose 2 ≤ 1 + 5 * (if 3 ≤ d then 1 else 0) := by
  interval_cases d <;> decide

/-- The sum of the six pool sizes is at most n - 4 + 5 times the number
of outside points seeing three or four marks on this carrier. -/
theorem overlap (T : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) (hL : L ∈ four T) :
    (∑ e ∈ (trace T L).powersetCard 2, (pool T L e).card) + 4 ≤
      T.card + 5 * (triplePoints T L).card := by
  have hfour := trace_four hL
  have hpart := partition T L
  have hsum : (∑ z ∈ off T L, (seen T L z).card.choose 2) ≤
      (off T L).card + 5 * (triplePoints T L).card := calc
    _ ≤ ∑ z ∈ off T L, (1 + 5 * (if 3 ≤ (seen T L z).card then 1 else 0)) := by
      apply sum_le_sum
      intro z _
      exact choose_bound _ ((card_filter_le ..).trans hfour.le)
    _ = _ := by
      have hcount : (triplePoints T L).card =
          ∑ z ∈ off T L, if 3 ≤ (seen T L z).card then 1 else 0 := card_filter _ _
      rw [sum_add_distrib, ← mul_sum, hcount]
      simp
  rw [pair_sum]
  omega

/-- If every native pool has size at least t, at least (6t + 4 - n)/5
outside points must see a native triple whenever the numerator is positive. -/
theorem common_threshold {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ four T) (t : ℕ)
    (ht : ∀ e ∈ (trace T L).powersetCard 2, t ≤ (pool T L e).card) :
    6*t + 4 ≤ T.card + 5*(triplePoints T L).card := by
  have h := sum_le_sum ht
  have hlo : 6*t ≤ ∑ e ∈ (trace T L).powersetCard 2, (pool T L e).card := by
    simpa [card_powersetCard, trace_four hL, show (4 : ℕ).choose 2 = 6 by decide] using h
  have hup := overlap T L hL
  omega

theorem disjoint_bound {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ four T) (hno : triplePoints T L = ∅) (t : ℕ)
    (ht : ∀ e ∈ (trace T L).powersetCard 2, t ≤ (pool T L e).card) :
    t ≤ (T.card - 4) / 6 := by
  have h := common_threshold hL t ht
  rw [hno] at h
  simp only [card_empty, Nat.mul_zero, Nat.add_zero] at h
  omega

private theorem good_row {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} {q : ℝ}
    (hg : L ∈ good T q) (e) (he : e ∈ (trace T L).powersetCard 2) :
    (T.card : ℝ) ≤ q * (pool T L e).card := by
  obtain ⟨hes, htwo⟩ := mem_powersetCard.mp he
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp htwo
  have hx : x ∈ trace T L := hes (by simp)
  have hy : y ∈ trace T L := hes (by simp)
  obtain ⟨hxT,hxL⟩ := mem_filter.mp hx
  obtain ⟨hyT,hyL⟩ := mem_filter.mp hy
  rw [pool_pair hx hy]
  exact (mem_filter.mp hg).2 x hxT hxL y hyT hyL hxy

/-- If a good carrier has H outside points seeing a native triple, then
5qH ≥ (6-q)n + 4q for the registered real threshold q. -/
theorem good_overlap {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} {q : ℝ}
    (hq : 0 ≤ q) (hg : L ∈ good T q) :
    (6-q)*T.card + 4*q ≤ (5*q)*(triplePoints T L).card := by
  have hL : L ∈ four T := (mem_filter.mp hg).1
  let m := ∑ e ∈ (trace T L).powersetCard 2, (pool T L e).card
  have hlo : (6 : ℝ)*T.card ≤ q*(m : ℝ) := by
    simpa [m, card_powersetCard, trace_four hL, show (4 : ℕ).choose 2 = 6 by decide,
      ← mul_sum] using sum_le_sum (good_row hg)
  have hur : (m : ℝ) + 4 ≤ T.card + 5*(triplePoints T L).card := by
    exact_mod_cast overlap T L hL
  have hscaled := mul_le_mul_of_nonneg_left hur hq
  nlinarith only [hlo,hscaled]

/-- For every real q ≤ 6, membership in the registered six-pair family
forces an off-carrier point that sees at least three native marks. -/
theorem good_forces_triple {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} {q : ℝ}
    (hq : q ≤ 6) (hg : L ∈ good T q) : (triplePoints T L).Nonempty := by
  have hL : L ∈ four T := (mem_filter.mp hg).1
  have hrow (e) (he : e ∈ (trace T L).powersetCard 2) :
      (T.card : ℝ) ≤ 6 * (pool T L e).card :=
    (good_row hg e he).trans (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _))
  have hr (e) (he : e ∈ (trace T L).powersetCard 2) :
      T.card ≤ 6 * (pool T L e).card := by exact_mod_cast hrow e he
  have h := sum_le_sum hr
  have hlo : 6*T.card ≤ 6*(∑ e ∈ (trace T L).powersetCard 2, (pool T L e).card) := by
    simpa [card_powersetCard, trace_four hL, show (4 : ℕ).choose 2 = 6 by decide, ← mul_sum] using h
  have hup := overlap T L hL
  apply card_pos.mp
  omega

#print axioms pair_sum
#print axioms disjoint_bound
#print axioms good_overlap
#print axioms good_forces_triple

end
end DisjointPools
