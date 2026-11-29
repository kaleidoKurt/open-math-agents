import ManyCurveCapture
import TripleCurveCapture

/-! A finite repeated-capture inequality using bounds for pairs of curves only.
The capture hypothesis is tested solely on the residual points. -/
namespace ManyCurveCapture
open EuclideanGeometry MvPolynomial Finset Filter Asymptotics
open scoped Classical
open OMA.R_Erdos101_erdos_101_R1
noncomputable section

/-- If half of a fixed family of lines remains and every such residual captures
g points, a rounds cannot cover more than the original point set. The union
estimate is applied only to products of two individual degree-D polynomials. -/
theorem iteration_bound {T : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (D B a : ℕ) (g : ℝ)
    (hB : ∀ F G : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ D →
      G ≠ 0 → G.totalDegree ≤ D → (twoOn A (zeros T F ∪ zeros T G)).card ≤ B)
    (hbudget : 2 * (a^2 * B) ≤ A.card)
    (capture : ∀ U ⊆ T, ∀ R ⊆ A, A.card ≤ 2 * R.card →
      (∀ L ∈ R, 3 ≤ (U.filter (fun p => p ∈ L)).card) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ D ∧ g ≤ (zeros U F).card) :
    (a : ℝ) * g ≤ T.card := by
  let V (J : Finset (MvPolynomial (Fin 2) ℝ)) := J.biUnion (zeros T)
  have inside J : V J ⊆ T := by
    intro x hx
    obtain ⟨F,_,h⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp h).1
  have iter j (hj : j ≤ a) : ∃ J : Finset (MvPolynomial (Fin 2) ℝ), J.card ≤ j ∧
      (∀ F ∈ J, F ≠ 0 ∧ F.totalDegree ≤ D) ∧ (j : ℝ)*g ≤ (V J).card := by
    induction j with
    | zero => exact ⟨∅,by simp,by simp,by simp [V]⟩
    | succ j ih =>
      obtain ⟨J,hJnum,hJ,hcovered⟩ := ih (by omega)
      let X := V J
      let U := T \ X
      let R := A \ twoOn A X
      have htwo := twoOn_union_le J (zeros T) A B (fun F hF G hG =>
        hB F G (hJ F hF).1 (hJ F hF).2 (hJ G hG).1 (hJ G hG).2)
      have hlim : J.card^2 * B ≤ a^2 * B := by gcongr; omega
      have hsplit := card_sdiff_add_card_eq_card (show twoOn A X ⊆ A from filter_subset ..)
      change (twoOn A X).card ≤ _ at htwo
      have hhalf : A.card ≤ 2 * R.card := by dsimp only [R]; omega
      obtain ⟨F,hF,hD,hgain⟩ := capture U sdiff_subset R sdiff_subset hhalf fun _ hL =>
        three_off hA hL
      have hnew : zeros U F ⊆ zeros T F := filter_subset_filter _ sdiff_subset
      have hdis : Disjoint X (zeros U F) := disjoint_left.mpr fun _ hx hy =>
        (mem_sdiff.mp (mem_filter.mp hy).1).2 hx
      have hsub : X ∪ zeros U F ⊆ V (insert F J) := by
        intro x hx
        obtain hx | hx := mem_union.mp hx
        · obtain ⟨G,hG,hxG⟩ := mem_biUnion.mp hx
          exact mem_biUnion.mpr ⟨G,mem_insert_of_mem hG,hxG⟩
        · exact mem_biUnion.mpr ⟨F,mem_insert_self ..,hnew hx⟩
      have hsum := card_le_card hsub
      rw [card_union_of_disjoint hdis] at hsum
      have hsumR : (X.card : ℝ) + (zeros U F).card ≤ (V (insert F J)).card := by exact_mod_cast hsum
      refine ⟨insert F J,(card_insert_le ..).trans (by omega),?_,?_⟩
      · intro G hG
        rcases mem_insert.mp hG with rfl | hG
        · exact ⟨hF,hD⟩
        · exact hJ G hG
      · change (j : ℝ)*g ≤ X.card at hcovered
        push_cast
        nlinarith only [hcovered,hgain,hsumR]
  obtain ⟨J,_,_,h⟩ := iter a le_rfl
  exact h.trans (by exact_mod_cast card_le_card (inside J))

/-- info: 'ManyCurveCapture.iteration_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms iteration_bound

/-- Once 2β is strictly smaller than η, a number of rounds of order n^β can
both exhaust gains of order n^(1-β) and keep all pairwise leakage below δn². -/
theorem power_rounds {δ c K β η : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hK : 0 ≤ K)
    (hβ : 0 ≤ β) (hgap : 2*β < η) :
    ∀ᶠ n : ℕ in atTop, ∃ a : ℕ,
      (n : ℝ) < a * (c * (n : ℝ)^(1-β)) ∧
      2 * (a : ℝ)^2 * (K * (n : ℝ)^(2-η)) ≤ δ * (n : ℝ)^2 := by
  let C := 1/c+1
  have hC : 0 < C := by dsimp [C]; positivity
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (η-2*β)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hgap)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ),ht.eventually (eventually_ge_atTop (2*C^2*K/δ))]
    with n hn hfar
  let x : ℝ := n
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast hn
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hpow : 1 ≤ x^β := Real.one_le_rpow hx1 hβ
  let a := ⌊x^β/c⌋₊+1
  have ha : x^β/c < (a : ℝ) := by simpa [a] using Nat.lt_floor_add_one (x^β/c)
  have haup : (a : ℝ) ≤ C*x^β := calc
    _ ≤ x^β/c+1 := by
      dsimp [a]
      push_cast
      linarith only [Nat.floor_le (by positivity : 0 ≤ x^β/c)]
    _ ≤ C*x^β := by dsimp [C]; rw [add_mul,one_mul,one_div,div_eq_inv_mul]; linarith
  have hid : x^β*x^(1-β) = x := by rw [← Real.rpow_add hx]; ring_nf; exact Real.rpow_one _
  have hmass := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp ha) (Real.rpow_pos_of_pos hx (1-β))
  have hconstant : 2*C^2*K ≤ δ*x^(η-2*β) := by
    have h := (div_le_iff₀ hδ).mp hfar
    simpa only [Function.comp_apply,mul_comm δ] using h
  have hexp : x^(η-2*β)*(x^β)^2*x^(2-η) = x^2 := by
    rw [← Real.rpow_mul_natCast hx.le,← Real.rpow_add hx,← Real.rpow_add hx]
    norm_num
    convert Real.rpow_two x using 2
    ring
  refine ⟨a,?_,?_⟩
  · change x < (a : ℝ) * (c*x^(1-β))
    nlinarith only [hmass,hid]
  · change 2*(a : ℝ)^2*(K*x^(2-η)) ≤ δ*x^2
    calc
      _ ≤ 2*(C*x^β)^2*(K*x^(2-η)) := by gcongr
      _ = (2*C^2*K)*((x^β)^2*x^(2-η)) := by ring
      _ ≤ (δ*x^(η-2*β))*((x^β)^2*x^(2-η)) := by gcongr
      _ = δ*x^2 := by rw [←hexp]; ring

/-- At each fixed triple density, the capture loss exponent must match the saving
at degree twice the selected degree. Constants and exponents may depend on density. -/
def MatchedPowerCapture : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ (D : ℕ) (β η c K : ℝ) (N : ℕ),
      0 ≤ β ∧ β ≤ 1 ∧ 2*β < η ∧ 0 < c ∧ 0 ≤ K ∧
      (∀ U : Finset ℝ², N ≤ U.card → NonCollinearFor 5 (U : Set ℝ²) →
        δ*(U.card : ℝ)^2 ≤ (TripleCurveCapture.triples U).card →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ D ∧
          c*(U.card : ℝ)^(1-β) ≤ (zeros U F).card) ∧
      (∀ T : Finset ℝ², N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
        ∀ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 → G.totalDegree ≤ 2*D →
          ((twoOn (four_lines_finite T).toFinset (zeros T G)).card : ℝ) ≤
            K * (T.card : ℝ)^(2-η))

/-- The competing exponents allow all rounds to use the same density and degree
thresholds. Thus genuinely sublinear point capture suffices for Erdős 101. -/
theorem erdos_101_of_matched_powers (h : MatchedPowerCapture) : type_of% @Erdos101.erdos_101 := by
  have config (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ T : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) →
      ((linesWithPointsFor 4 (T : Set ℝ²)).ncard : ℝ) ≤ ε*(T.card : ℝ)^2 := by
    let δ := ε/2
    have hδ : 0 < δ := half_pos hε
    obtain ⟨D,β,η,c,K,N,hβ,hβ1,hgap,hc,hK,hcap,hsparse⟩ := h δ hδ
    let gain := c * δ^(1-β)
    have hg : 0 < gain := mul_pos hc (Real.rpow_pos_of_pos hδ _)
    obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp (power_rounds hε hg hK hβ hgap)
    obtain ⟨N₂,hN₂⟩ := exists_nat_gt ((N : ℝ)/δ)
    refine ⟨max 1 (max N (max N₁ N₂)),?_⟩
    intro T hlarge hT
    let n : ℝ := T.card
    have hn : 0 < n := by dsimp [n]; exact_mod_cast (show 0 < T.card by omega)
    have hN₂' : (N : ℝ) ≤ δ*n := calc
      _ ≤ δ*N₂ := by linarith [(div_lt_iff₀ hδ).mp hN₂]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp [n]; exact_mod_cast (show N₂ ≤ T.card by omega)) hδ.le
    let A := (four_lines_finite T).toFinset
    have hA L (hL : L ∈ A) : L ∈ linesWithPointsFor 4 (T : Set ℝ²) := (four_lines_finite T).mem_toFinset.mp hL
    rw [Set.ncard_eq_toFinset_card _ (four_lines_finite T)]
    change (A.card : ℝ) ≤ ε*n^2
    by_contra! hmany
    obtain ⟨a,ha,hbudget⟩ := hN₁ T.card (by omega)
    change n < a*(gain*n^(1-β)) at ha
    change 2*(a : ℝ)^2*(K * n^(2-η)) ≤ ε*n^2 at hbudget
    let B := ⌊K*n^(2-η)⌋₊
    have hBbound : (B : ℝ) ≤ K*n^(2-η) := Nat.floor_le (mul_nonneg hK (Real.rpow_nonneg hn.le _))
    have hbudgetN : 2*(a^2*B) ≤ A.card := by
      have hs : 2*(a : ℝ)^2*(B : ℝ) ≤ A.card := calc
        _ ≤ 2*(a : ℝ)^2*(K*n^(2-η)) := by gcongr
        _ ≤ A.card := hbudget.trans hmany.le
      exact_mod_cast (by linarith only [hs] : (2 : ℝ)*((a : ℝ)^2*(B : ℝ)) ≤ A.card)
    have hpair (F G : MvPolynomial (Fin 2) ℝ) (hF : F ≠ 0) (hdF : F.totalDegree ≤ D)
        (hG : G ≠ 0) (hdG : G.totalDegree ≤ D) : (twoOn A (zeros T F ∪ zeros T G)).card ≤ B := by
      have he : zeros T F ∪ zeros T G = zeros T (F*G) := by
        ext x
        simp only [zeros,mem_union,mem_filter,map_mul,mul_eq_zero]
        tauto
      rw [he]
      apply Nat.le_floor
      exact hsparse T (by omega) hT _ (mul_ne_zero hF hG) ((totalDegree_mul ..).trans (by omega))
    apply (not_le_of_gt ha)
    apply iteration_bound hA D B a (gain*n^(1-β)) hpair hbudgetN
    intro U hUT R hRA hhalf hthree
    have hR (L) (hL : L ∈ R) := hA L (hRA hL)
    have hhalfR : (A.card : ℝ) ≤ 2*R.card := by exact_mod_cast hhalf
    have hdense : δ*n^2 ≤ R.card := by dsimp [δ]; linarith only [hmany,hhalfR]
    have hmeet L (hL : L ∈ R) : ∃ p ∈ U, p ∈ L := by
      have h3 := hthree L hL
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (U.filter (fun x => x ∈ L)).card by omega)
      exact ⟨x,mem_filter.mp hx⟩
    have hsize : (R.card : ℝ) ≤ U.card*n := by
      dsimp [n]; exact_mod_cast OMA.R_Erdos101_erdos_101_R1_H1_R1.lines_meeting_points hUT hR hmeet
    have hlinear : δ*n ≤ (U.card : ℝ) := by
      apply le_of_mul_le_mul_right (a := n) _ hn
      nlinarith only [hsize,hdense]
    have ht : δ*(U.card : ℝ)^2 ≤ (TripleCurveCapture.triples U).card := calc
      _ ≤ δ*n^2 := by dsimp [n]; gcongr
      _ ≤ R.card := hdense
      _ ≤ _ := by exact_mod_cast TripleCurveCapture.lines_le_residual_triples (fun L hL => ⟨hR L hL,hthree L hL⟩)
    obtain ⟨F,hF,hd,hgain⟩ := hcap U (by exact_mod_cast hN₂'.trans hlinear) (hT.subset hUT) ht
    refine ⟨F,hF,hd,le_trans ?_ hgain⟩
    change (c * δ^(1-β))*n^(1-β) ≤ c*(U.card : ℝ)^(1-β)
    rw [mul_assoc,← Real.mul_rpow hδ.le hn.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg hδ.le hn.le) hlinear (by linarith)) hc.le
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨N,hN⟩ := config ε hε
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

/-- info: 'ManyCurveCapture.erdos_101_of_matched_powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms erdos_101_of_matched_powers

end
end ManyCurveCapture
