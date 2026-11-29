import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1

/-! A conditional reduction using only the residual set in the inverse hypothesis.
The bounded product iteration and finite pencil counts are provided by the registered
R1.H1.R1 reduction by @ubuwaits. The final supremum argument follows the same author's R1
reduction. -/
namespace TripleCurveCapture
open EuclideanGeometry MvPolynomial Finset Asymptotics Filter
open scoped Classical
open OMA.R_Erdos101_erdos_101_R1_H1_R1
noncomputable section

/-- All unordered collinear triples of distinct points, including those on four-point lines. -/
def triples (U : Finset ℝ²) : Finset (Finset ℝ²) :=
  (U.powersetCard 3).filter fun e => Collinear ℝ (e : Set ℝ²)

/-- Capture some fixed fraction of the residual points on a nonzero bounded-degree
curve whenever their collinear triples have fixed quadratic density. -/
def WeakThreeLineCurveCapture : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ U : Finset ℝ², N ≤ U.card → NonCollinearFor 5 (U : Set ℝ²) →
      δ * (U.card : ℝ)^2 ≤ (triples U).card →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * U.card ≤ (U.filter (fun p => eval (fun i => p i) F = 0)).card

/-- Uniform little-o estimate for every nonzero polynomial of fixed bounded degree.
The other marked points of the ambient four-point line are unrestricted. -/
def TwoOnCurveSparsity : Prop :=
  ∀ D : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ D →
      (({L ∈ linesWithPointsFor 4 (S : Set ℝ²) |
        2 ≤ (S.filter (fun p => p ∈ L ∧ eval (fun i => p i) F = 0)).card}).ncard : ℝ)
          ≤ ε * (S.card : ℝ)^2

/-- Different carriers produce different residual triples even if a carrier still has
all four points available. -/
theorem lines_le_residual_triples {S U : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      3 ≤ (U.filter (fun p => p ∈ L)).card) : A.card ≤ (triples U).card := by
  let sel (L : AffineSubspace ℝ ℝ²) :=
    if h : L ∈ A then (exists_subset_card_eq (hA L h).2).choose else ∅
  have hs L (hL : L ∈ A) : sel L ⊆ U.filter (fun p => p ∈ L) ∧ (sel L).card = 3 := by
    simpa only [sel,dif_pos hL] using (exists_subset_card_eq (hA L hL).2).choose_spec
  apply card_le_card_of_injOn sel
  · intro L hL
    obtain ⟨hsub,hcard⟩ := hs L hL
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsub.trans (filter_subset ..),hcard⟩,?_⟩
    obtain ⟨x,y,z,_,_,_,heq⟩ := card_eq_three.mp hcard
    obtain ⟨⟨a, _, b, _, _, hab⟩, _⟩ := (hA L hL).1
    have hpoint (p) (hp : p ∈ ({x,y,z} : Finset ℝ²)) : p ∈ line[ℝ,a,b] := by
      rw [hab]
      exact (mem_filter.mp (hsub (heq ▸ hp))).2
    rw [heq]
    simpa using collinear_triple_of_mem_affineSpan_pair
      (hpoint x (by simp)) (hpoint y (by simp)) (hpoint z (by simp))
  · intro L hL M hM heq
    obtain ⟨hsub,hcard⟩ := hs L hL
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < (sel L).card by omega)
    have hsM := (hs M hM).1
    exact (OMA.R_Erdos101_erdos_101_R1.line_through (hA L hL).1
      (mem_filter.mp (hsub hx)).2 (mem_filter.mp (hsub hy)).2 hxy).symm.trans
      (OMA.R_Erdos101_erdos_101_R1.line_through (hA M hM).1
        (mem_filter.mp (hsM (heq ▸ hx))).2 (mem_filter.mp (hsM (heq ▸ hy))).2 hxy)

/-- The ambient and residual normalizations differ by at most the fixed density
factor. This supplies exactly the inverse hypothesis of the registered iteration. -/
theorem weak_implies_unmarked (h : WeakThreeLineCurveCapture) :
    OMA.R_Erdos101_erdos_101_R1_H1_R1.H1 := by
  intro δ hδ
  obtain ⟨d,c,hc,N,hN⟩ := h δ hδ
  obtain ⟨K,hK⟩ := exists_nat_gt ((N : ℝ) / δ)
  refine ⟨d,c*δ,mul_pos hc hδ,max 1 K,?_⟩
  intro S U hn hUS hcap A hdense hlines
  have hpos : 0 < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have hmeet L (hL : L ∈ A) : ∃ p ∈ U, p ∈ L := by
    have hthree := (hlines L hL).2
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (U.filter (fun p => p ∈ L)).card by omega)
    exact ⟨p,mem_filter.mp hp⟩
  have hsize : (A.card : ℝ) ≤ U.card * (S.card : ℝ) := by
    exact_mod_cast lines_meeting_points hUS (fun L hL => (hlines L hL).1) hmeet
  have hlinear : δ * S.card ≤ (U.card : ℝ) := by
    apply le_of_mul_le_mul_right (a := (S.card : ℝ)) _ hpos
    nlinarith only [hdense,hsize]
  have hthreshold : (N : ℝ) ≤ U.card := calc
    _ ≤ δ * K := by linarith [(div_lt_iff₀ hδ).mp hK]
    _ ≤ δ * S.card := mul_le_mul_of_nonneg_left
      (by exact_mod_cast (show K ≤ S.card by omega)) hδ.le
    _ ≤ _ := hlinear
  have hcount : δ*(U.card : ℝ)^2 ≤ (triples U).card := calc
    _ ≤ δ*(S.card : ℝ)^2 := by gcongr
    _ ≤ A.card := hdense
    _ ≤ _ := by exact_mod_cast lines_le_residual_triples hlines
  obtain ⟨F,hF,hd,hgain⟩ := hN U (by exact_mod_cast hthreshold) (hcap.subset hUS) hcount
  refine ⟨F,hF,hd,?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hlinear hc.le).trans hgain

theorem configuration_bound_of_unmarked (capture : OMA.R_Erdos101_erdos_101_R1_H1_R1.H1)
    (sparse : TwoOnCurveSparsity)
    (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
    NonCollinearFor 5 (S : Set ℝ²) →
    ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) ≤ ε * (S.card : ℝ)^2 := by
  obtain ⟨D,N,hN⟩ := two_points_on_curve capture (ε/2) (half_pos hε)
  obtain ⟨K,hK⟩ := sparse D (ε/2) (half_pos hε)
  refine ⟨max N K,?_⟩
  intro S hn hcap
  let hf := OMA.R_Erdos101_erdos_101_R1.four_lines_finite S
  let A := hf.toFinset
  have hA (L) (hL : L ∈ A) : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := hf.mem_toFinset.mp hL
  obtain ⟨F,hF,hd,hoff⟩ := hN S ((le_max_left ..).trans hn) hcap A hA
  let B := A.filter fun L => 3 ≤ (S.filter (fun p => p ∈ L ∧ eval (fun i => p i) F ≠ 0)).card
  let G := {L ∈ linesWithPointsFor 4 (S : Set ℝ²) |
    2 ≤ (S.filter (fun p => p ∈ L ∧ eval (fun i => p i) F = 0)).card}
  have hG : G.Finite := hf.subset (fun _ hL => hL.1)
  have hrem : A \ B ⊆ hG.toFinset := by
    intro L hL
    obtain ⟨hLA,hLB⟩ := mem_sdiff.mp hL
    exact hG.mem_toFinset.mpr ⟨hA L hLA,two_on_of_at_most_two_off (hA L hLA) F
      (fun h => hLB (mem_filter.mpr ⟨hLA,h⟩))⟩
  have hon := hK S ((le_max_right ..).trans hn) hcap F hF hd
  change (G.ncard : ℝ) ≤ _ at hon
  rw [Set.ncard_eq_toFinset_card _ hG] at hon
  have hcnt : ((A \ B).card : ℝ) ≤ hG.toFinset.card := by exact_mod_cast card_le_card hrem
  have hpartition : ((A \ B).card : ℝ) + B.card = A.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show B ⊆ A from filter_subset ..)
  change (B.card : ℝ) < _ at hoff
  rw [Set.ncard_eq_toFinset_card _ hf]
  change (A.card : ℝ) ≤ _
  linarith

theorem configuration_bound (capture : WeakThreeLineCurveCapture) (sparse : TwoOnCurveSparsity)
    (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
    NonCollinearFor 5 (S : Set ℝ²) →
    ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) ≤ ε * (S.card : ℝ)^2 :=
  configuration_bound_of_unmarked (weak_implies_unmarked capture) sparse ε hε

theorem erdos_101_of_unmarked :
    OMA.R_Erdos101_erdos_101_R1_H1_R1.H1 → TwoOnCurveSparsity →
      type_of% @Erdos101.erdos_101 := by
  intro capture sparse
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨N,hN⟩ := configuration_bound_of_unmarked capture sparse ε hε
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (sq_nonneg _)]
  have hmax : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε * (n : ℝ)^2⌋₊ := by
    apply csSup_le'
    rintro b ⟨S,hcard,hfin,hcap,rfl⟩
    let T := hfin.toFinset
    have hset : (T : Set ℝ²) = S := hfin.coe_toFinset
    have hcardT : T.card = n := (Set.ncard_eq_toFinset_card S hfin).symm.trans hcard
    apply Nat.le_floor
    simpa only [hset,hcardT] using hN T (hcardT ▸ hn) (hset ▸ hcap)
  exact (Nat.cast_le.mpr hmax).trans (Nat.floor_le (mul_nonneg hε.le (sq_nonneg _)))

theorem erdos_101_of_weak_capture :
    WeakThreeLineCurveCapture → TwoOnCurveSparsity → type_of% @Erdos101.erdos_101 :=
  fun capture => erdos_101_of_unmarked (weak_implies_unmarked capture)

/-- info: 'TripleCurveCapture.erdos_101_of_weak_capture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms erdos_101_of_weak_capture

/-- The original asymptotic estimate makes the dense ambient premise of the
registered inverse conjecture impossible above a density-dependent threshold. -/
theorem unmarked_of_original (ho : type_of% @Erdos101.erdos_101) :
    OMA.R_Erdos101_erdos_101_R1_H1_R1.H1 := by
  intro δ hδ
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ho.bound (half_pos hδ))
  refine ⟨0,1,zero_lt_one,max 1 N,?_⟩
  intro S U hn _ hcap A hdense hlines
  have hmax : (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
      Erdos101.numLinesWithFourPointMax S.card := by
    apply le_csSup
    · refine ⟨S.card^2,?_⟩
      rintro _ ⟨V,hsize,hfinite,_,rfl⟩
      let T := hfinite.toFinset
      have hset : (T : Set ℝ²) = V := hfinite.coe_toFinset
      have hsizeT : T.card = S.card := (Set.ncard_eq_toFinset_card V hfinite).symm.trans hsize
      let hf := OMA.R_Erdos101_erdos_101_R1.four_lines_finite T
      have hpair := OMA.R_Erdos101_erdos_101_R1.pair_bound (S := T) (A := hf.toFinset)
        (fun L hL => hf.mem_toFinset.mp hL)
      have hsq := Nat.mul_le_mul_left T.card (Nat.sub_le T.card 1)
      rw [← sq,hsizeT] at hsq
      rw [← Set.ncard_eq_toFinset_card _ hf,hset,hsizeT] at hpair
      omega
    · exact ⟨(S : Set ℝ²),Set.ncard_coe_finset _,S.finite_toSet,hcap,rfl⟩
  have hfamily : A.card ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard := by
    rw [Set.ncard_eq_toFinset_card _ (OMA.R_Erdos101_erdos_101_R1.four_lines_finite S)]
    exact card_le_card (fun L hL => Set.Finite.mem_toFinset _ |>.mpr (hlines L hL).1)
  have hle : (A.card : ℝ) ≤ Erdos101.numLinesWithFourPointMax S.card := by
    exact_mod_cast hfamily.trans hmax
  have hsmall := hN S.card ((le_max_right ..).trans hn)
  change ‖(Erdos101.numLinesWithFourPointMax S.card : ℝ)‖ ≤
    (δ/2) * ‖(S.card : ℝ)^2‖ at hsmall
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (sq_nonneg _)] at hsmall
  have hpos : 0 < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  exact (not_le_of_gt (mul_lt_mul_of_pos_right (half_lt_self hδ) (sq_pos_of_pos hpos))
    (hdense.trans (hle.trans hsmall))).elim

/-- Assuming uniform two-on-curve sparsity, the registered unmarked capture
hypothesis is equivalent to the original Erdős conjecture. -/
theorem registered_unmarked_iff_original (sparse : TwoOnCurveSparsity) :
    OMA.R_Erdos101_erdos_101_R1_H1_R1.H1 ↔ type_of% @Erdos101.erdos_101 :=
  ⟨fun capture => erdos_101_of_unmarked capture sparse,unmarked_of_original⟩

/-- info: 'TripleCurveCapture.registered_unmarked_iff_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms registered_unmarked_iff_original

end
end TripleCurveCapture
