import AmbientSix

/-! Exact uniform criterion for Erdős 101 using only four-point carriers for
which every pair has many external common neighbors in the ambient configuration. -/
namespace AmbientSix
open Finset EuclideanGeometry ProjectivePruning Filter Asymptotics
open scoped Classical
noncomputable section

/-- For positive q the test is exactly n/q ≤ the number of external common
four-line neighbors, separately for every distinct pair on this carrier. -/
def good (T : Finset ℝ²) (q : ℝ) : Finset (AffineSubspace ℝ ℝ²) :=
  (four T).filter fun L => ∀ x ∈ T, x∈L → ∀ y ∈ T, y∈L → x≠y →
    (T.card : ℝ) ≤ q*(external T L x y).card

/-- Division-free membership test at an integer reciprocal threshold. -/
theorem mem_good_nat (T : Finset ℝ²) (q : ℕ) (L : AffineSubspace ℝ ℝ²) :
    L ∈ good T q ↔ L ∈ four T ∧ ∀ x ∈ T, x∈L → ∀ y ∈ T, y∈L → x≠y →
        T.card ≤ q*(external T L x y).card := by
  simp only [good,mem_filter]
  constructor
  · rintro ⟨hL,h⟩
    exact ⟨hL,fun x hx hxL y hy hyL hxy => by exact_mod_cast h x hx hxL y hy hyL hxy⟩
  · rintro ⟨hL,h⟩
    exact ⟨hL,fun x hx hxL y hy hyL hxy => by exact_mod_cast h x hx hxL y hy hyL hxy⟩

private theorem four_le_max (T : Finset ℝ²) (hc : NonCollinearFor 5 (T : Set ℝ²)) :
    (four T).card ≤ Erdos101.numLinesWithFourPointMax T.card := by
  rw [four_card]
  apply le_csSup
  · refine ⟨T.card^2,?_⟩
    rintro _ ⟨V,hv,hfin,_,rfl⟩
    let B := hfin.toFinset
    have hB : B.card = T.card := (Set.ncard_eq_toFinset_card V hfin).symm.trans hv
    let lines := (B ×ˢ B).image (fun xy : ℝ² × ℝ² => line[ℝ,xy.1,xy.2])
    have hsub : linesWithPointsFor 4 V ⊆ (lines : Set (AffineSubspace ℝ ℝ²)) := by
      rintro L ⟨⟨p,hp,q,hq,_,rfl⟩,_⟩
      exact mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hfin.mem_toFinset.mpr hp,hfin.mem_toFinset.mpr hq⟩,rfl⟩
    calc _ ≤ (lines : Set (AffineSubspace ℝ ℝ²)).ncard := Set.ncard_le_ncard hsub lines.finite_toSet
         _ = lines.card := Set.ncard_coe_finset _
         _ ≤ (B ×ˢ B).card := card_image_le
         _ = T.card^2 := by rw [card_product,hB,sq]
  · exact ⟨(T:Set ℝ²),Set.ncard_coe_finset _,T.finite_toSet,hc,rfl⟩

private theorem original_implies_good (ho : type_of% @Erdos101.erdos_101)
    (q s : ℝ) (hs : 0<s) : ∃ N : ℕ, ∀ T : Finset ℝ², N≤T.card →
      NonCollinearFor 5 (T : Set ℝ²) → s*(good T q).card < (T.card : ℝ)^2 := by
  obtain ⟨N,h⟩ := eventually_atTop.mp (ho.bound (show 0<1/(2*s) by positivity))
  refine ⟨max N 1,?_⟩
  intro T hT hc
  have hb := h T.card ((le_max_left ..).trans hT)
  change ‖(Erdos101.numLinesWithFourPointMax T.card : ℝ)‖ ≤ 1/(2*s)*‖(T.card:ℝ)^2‖ at hb
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (sq_nonneg _),one_div_mul_eq_div] at hb
  have hle : (good T q).card ≤ Erdos101.numLinesWithFourPointMax T.card :=
    (card_le_card (filter_subset ..)).trans (four_le_max T hc)
  have hu := (le_div_iff₀ (show 0<2*s by positivity)).mp ((Nat.cast_le.mpr hle).trans hb)
  have hn : 0 < (T.card:ℝ) := Nat.cast_pos.mpr (by omega)
  nlinarith only [hu,sq_pos_of_pos hn]

/-- Failure of the original produces fixed q,c>0 and arbitrarily large capped
sets with at least n²/c full six-pair carriers at the fixed threshold n/q. -/
theorem dense_good_of_failure (hf : ¬ (type_of% @Erdos101.erdos_101)) :
    ∃ q c : ℕ, 0<q ∧ 0<c ∧ ∀ N : ℕ, ∃ T : Finset ℝ², N≤T.card ∧
      NonCollinearFor 5 (T : Set ℝ²) ∧ T.card^2 ≤ c*(good T q).card := by
  obtain ⟨c,hc,hden⟩ := dense_of_failure hf
  have hcR : 0 < (c:ℝ) := Nat.cast_pos.mpr hc
  obtain ⟨η,hη,M,h⟩ := all_six_outside_exception (1/(2*(c:ℝ))) (by positivity)
  obtain ⟨q,hq⟩ := exists_nat_gt (1/η)
  have hqR : (0:ℝ) < q := lt_trans (by positivity) hq
  have hqη : 1 ≤ (q:ℝ)*η := ((div_lt_iff₀ hη).mp hq).le
  refine ⟨q,2*c,Nat.cast_pos.mp hqR,by positivity,?_⟩
  intro N
  obtain ⟨T,hT,hcap,hd⟩ := hden (max N M)
  obtain ⟨E,_,hE,hrest⟩ := h T ((le_max_right ..).trans hT)
  have hsub : four T ⊆ E ∪ good T q := by
    intro L hL
    by_cases he : L∈E
    · exact mem_union_left _ he
    apply mem_union_right _ (mem_filter.mpr ⟨hL,?_⟩)
    intro x hx hxL y hy hyL hxy
    calc (T.card:ℝ) = 1*T.card := (one_mul _).symm
         _ ≤ ((q:ℝ)*η)*T.card := mul_le_mul_of_nonneg_right hqη (Nat.cast_nonneg _)
         _ = (q:ℝ)*(η*T.card) := mul_assoc ..
         _ ≤ _ := mul_le_mul_of_nonneg_left (hrest L hL he x hx hxL y hy hyL hxy) hqR.le
  have hp := (card_le_card hsub).trans (card_union_le ..)
  rw [←four_card] at hd
  have hdn : (T.card:ℝ)^2 ≤ (c:ℝ)*((E.card:ℝ)+(good T q).card) := by
    exact_mod_cast hd.trans (Nat.mul_le_mul_left _ hp)
  rw [one_div_mul_eq_div] at hE
  have hsmall := (lt_div_iff₀ (show 0<2*(c:ℝ) by positivity)).mp hE
  refine ⟨T,(le_max_left ..).trans hT,hcap,?_⟩
  have hbig : (T.card:ℝ)^2 ≤ (2*(c:ℝ))*(good T q).card := by nlinarith only [hdn,hsmall]
  exact_mod_cast hbig

/-- Exact natural-number criterion with both positive reciprocal densities fixed
before the size threshold, uniform over all no-five configurations of that size. -/
theorem original_iff_good_counts : (type_of% @Erdos101.erdos_101) ↔
    ∀ q s : ℕ, 0<q → 0<s → ∃ N : ℕ, ∀ T : Finset ℝ², N≤T.card →
      NonCollinearFor 5 (T : Set ℝ²) → s*(good T q).card < T.card^2 := by
  constructor
  · intro ho q s _ hs
    obtain ⟨N,h⟩ := original_implies_good ho q s (Nat.cast_pos.mpr hs)
    exact ⟨N,fun T hn hc => by exact_mod_cast h T hn hc⟩
  · intro h
    by_contra hf
    obtain ⟨q,s,hq,hs,hd⟩ := dense_good_of_failure hf
    obtain ⟨N,hN⟩ := h q s hq hs
    obtain ⟨T,hT,hc,hbig⟩ := hd N
    exact (hN T hT hc).not_ge hbig

/-- The same equivalence with all positive real thresholds. -/
theorem original_iff_good_real : (type_of% @Erdos101.erdos_101) ↔
    ∀ q s : ℝ, 0<q → 0<s → ∃ N : ℕ, ∀ T : Finset ℝ², N≤T.card →
      NonCollinearFor 5 (T : Set ℝ²) → s*(good T q).card < (T.card:ℝ)^2 := by
  refine ⟨fun ho q s _ hs => original_implies_good ho q s hs,?_⟩
  intro h
  apply original_iff_good_counts.mpr
  intro q s hq hs
  obtain ⟨N,hN⟩ := h q s (Nat.cast_pos.mpr hq) (Nat.cast_pos.mpr hs)
  exact ⟨N,fun T hn hc => by exact_mod_cast hN T hn hc⟩

/-- info: 'AmbientSix.mem_good_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mem_good_nat
/-- info: 'AmbientSix.dense_good_of_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dense_good_of_failure
/-- info: 'AmbientSix.original_iff_good_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms original_iff_good_counts
/-- info: 'AmbientSix.original_iff_good_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms original_iff_good_real

end
end AmbientSix
