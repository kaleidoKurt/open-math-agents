import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1

/-! Finite counts for a family of curves. The pair and pencil facts for the underlying
four-point lines come from the registered reductions of @ubuwaits. -/
namespace ManyCurveCapture
open EuclideanGeometry MvPolynomial Finset
open scoped Classical
open OMA.R_Erdos101_erdos_101_R1
noncomputable section

/-- The members of the line family with at least two marked points in X. -/
def twoOn (A : Finset (AffineSubspace ℝ ℝ²)) (X : Finset ℝ²) :=
  A.filter fun L => 2 ≤ (X.filter (fun x => x ∈ L)).card

/-- The chosen indices can have identical point sets. Two distinct covered marks
always come from the union attached to some ordered pair of indices. -/
theorem twoOn_union_le {ι : Type*} (I : Finset ι) (C : ι → Finset ℝ²)
    (A : Finset (AffineSubspace ℝ ℝ²)) (B : ℕ)
    (hB : ∀ i ∈ I, ∀ j ∈ I, (twoOn A (C i ∪ C j)).card ≤ B) :
    (twoOn A (I.biUnion C)).card ≤ I.card^2 * B := by
  let J := I ×ˢ I
  let F (ij : ι × ι) := twoOn A (C ij.1 ∪ C ij.2)
  have hs : twoOn A (I.biUnion C) ⊆ J.biUnion F := by
    intro L hL
    obtain ⟨hLA,hh⟩ := mem_filter.mp hL
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hh
    obtain ⟨hxU,hxL⟩ := mem_filter.mp hx
    obtain ⟨hyU,hyL⟩ := mem_filter.mp hy
    obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hxU
    obtain ⟨j,hj,hyj⟩ := mem_biUnion.mp hyU
    refine mem_biUnion.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,mem_filter.mpr ⟨hLA,?_⟩⟩
    exact one_lt_card.mpr ⟨x,mem_filter.mpr ⟨mem_union_left _ hxi,hxL⟩,
      y,mem_filter.mpr ⟨mem_union_right _ hyj,hyL⟩,hxy⟩
  calc
    _ ≤ (J.biUnion F).card := card_le_card hs
    _ ≤ ∑ ij ∈ J, (F ij).card := card_biUnion_le
    _ ≤ ∑ _ ∈ J, B := sum_le_sum (fun ij hij => hB _ (mem_product.mp hij).1 _ (mem_product.mp hij).2)
    _ = _ := by simp [J,sq]

/-- A four-point line with at most one covered mark has at least three residual marks. -/
theorem three_off {T X : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) {L}
    (hL : L ∈ A \ twoOn A X) : 3 ≤ ((T \ X).filter (fun x => x ∈ L)).card := by
  obtain ⟨hLA,hnot⟩ := mem_sdiff.mp hL
  have hf := four_points (hA L hLA)
  have hfew : (X.filter (fun x => x ∈ L)).card < 2 :=
    lt_of_not_ge fun h => hnot (mem_filter.mpr ⟨hLA,h⟩)
  have hcover : T.filter (fun x => x ∈ L) ⊆
      (X.filter (fun x => x ∈ L)) ∪ ((T \ X).filter (fun x => x ∈ L)) := by
    intro x hx
    obtain ⟨hxT,hxL⟩ := mem_filter.mp hx
    by_cases hxX : x ∈ X
    · exact mem_union_left _ (mem_filter.mpr ⟨hxX,hxL⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxT,hxX⟩,hxL⟩)
  have hbound := (card_le_card hcover).trans (card_union_le ..)
  omega

/-- Each residual line contains at least three outliers and accounts for at least
three distinct outlier pairs. A pair belongs to at most one such line. -/
theorem residual_pair_bound (T X : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    3 * (A \ twoOn A X).card ≤ (T \ X).card.choose 2 := by
  let R := A \ twoOn A X
  let U := T \ X
  let pairs (L : AffineSubspace ℝ ℝ²) := (U.filter (fun x => x ∈ L)).powersetCard 2
  have hpair L (hL : L ∈ R) : 3 ≤ (pairs L).card := by
    simp only [pairs,card_powersetCard]
    exact Nat.choose_le_choose 2 (three_off hA hL)
  have hd : (R : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pairs := by
    intro L hL M hM hne
    apply disjoint_left.mpr
    intro e heL heM
    obtain ⟨hsubL,hcard⟩ := mem_powersetCard.mp heL
    have hsubM := (mem_powersetCard.mp heM).1
    obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp hcard
    have hx : x ∈ e := he ▸ (by simp)
    have hy : y ∈ e := he ▸ (by simp)
    exact hne ((line_through (hA L (mem_sdiff.mp hL).1)
      (mem_filter.mp (hsubL hx)).2 (mem_filter.mp (hsubL hy)).2 hxy).symm.trans
      (line_through (hA M (mem_sdiff.mp hM).1)
        (mem_filter.mp (hsubM hx)).2 (mem_filter.mp (hsubM hy)).2 hxy))
  have hs : R.biUnion pairs ⊆ U.powersetCard 2 := by
    intro e he
    obtain ⟨L,_,heL⟩ := mem_biUnion.mp he
    exact powersetCard_mono (filter_subset ..) heL
  calc
    _ = ∑ _ ∈ R, 3 := by simp [R,mul_comm]
    _ ≤ ∑ L ∈ R, (pairs L).card := sum_le_sum hpair
    _ = (R.biUnion pairs).card := (card_biUnion hd).symm
    _ ≤ (U.powersetCard 2).card := card_le_card hs
    _ = _ := card_powersetCard ..

/-- At most a²B four-point lines use two covered marks. The other lines
use disjoint families of outlier pairs. -/
theorem family_bound {ι : Type*} (T : Finset ℝ²) (I : Finset ι) (C : ι → Finset ℝ²)
    (A : Finset (AffineSubspace ℝ ℝ²)) (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (B : ℕ) (hB : ∀ i ∈ I, ∀ j ∈ I, (twoOn A (C i ∪ C j)).card ≤ B) :
    A.card ≤ I.card^2 * B + (T \ I.biUnion C).card.choose 2 := by
  have hcovered := twoOn_union_le I C A B hB
  have hrest := residual_pair_bound T (I.biUnion C) A hA
  have he := card_sdiff_add_card_eq_card (show twoOn A (I.biUnion C) ⊆ A from filter_subset ..)
  omega

/-- Zeros of F among T. -/
def zeros (T : Finset ℝ²) (F : MvPolynomial (Fin 2) ℝ) : Finset ℝ² :=
  T.filter fun p => eval (fun i => p i) F = 0

/-- A degree-2D bound for two marks on one curve applies to every pair of
curves of degree at most D, also when the curves coincide. -/
theorem polynomial_family_bound {ι : Type*} (T : Finset ℝ²) (I : Finset ι)
    (F : ι → MvPolynomial (Fin 2) ℝ) (D B : ℕ)
    (hF : ∀ i ∈ I, F i ≠ 0 ∧ (F i).totalDegree ≤ D)
    (hB : ∀ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 → G.totalDegree ≤ 2*D →
      (twoOn (four_lines_finite T).toFinset (zeros T G)).card ≤ B) :
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤
      I.card^2 * B + (T \ I.biUnion (fun i => zeros T (F i))).card.choose 2 := by
  rw [Set.ncard_eq_toFinset_card _ (four_lines_finite T)]
  apply family_bound T I _ _ (fun L hL => (four_lines_finite T).mem_toFinset.mp hL)
  intro i hi j hj
  have hz : zeros T (F i) ∪ zeros T (F j) = zeros T (F i * F j) := by
    ext x
    simp only [zeros,mem_union,mem_filter,map_mul,mul_eq_zero]
    tauto
  rw [hz]
  exact hB _ (mul_ne_zero (hF i hi).1 (hF j hj).1)
    ((totalDegree_mul ..).trans (by have := (hF i hi).2; have := (hF j hj).2; omega))

/-- info: 'ManyCurveCapture.polynomial_family_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms polynomial_family_bound

end
end ManyCurveCapture
