import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3
import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R4
import Mathlib

/-! A uniform count for one opposite pair at a time is equivalent to Erdős 101.
The proof uses the triangle removal argument of @Masselorc with earlier lemmas
of @barislabs (PR 40754), the triangle-degree inequality by @DPS0340 (PR 46201),
and the four-line finiteness and pair bound of @Narden91's curve reduction.
The setup of common roots uses the anchor framework of @ubuwaits.
The density extraction, two directions and exact type check are by @kaleidoKurt's
team. This file proves the equivalence. Its geometric count is an open problem. -/

open EuclideanGeometry
open scoped Classical
namespace ConverseTriangles
private lemma eq_of_mem_line_of_ne {a b x y : ℝ²}
    (hx : x ∈ affineSpan ℝ ({a, b} : Set ℝ²))
    (hy : y ∈ affineSpan ℝ ({a, b} : Set ℝ²))
    (hxy : x ≠ y) :
    affineSpan ℝ ({x, y} : Set ℝ²) = affineSpan ℝ ({a, b} : Set ℝ²) := by
  apply le_antisymm
  · refine affineSpan_le.mpr ?_
    intro p hp
    rcases hp with rfl | rfl
    · exact hx
    · exact hy
  · obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
    obtain ⟨v, hv⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hy
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hu hv
    have huv : v - u ≠ 0 := by
      intro h0
      have heq : u = v := by linarith
      apply hxy
      rw [← hu, ← hv, heq]
    have hyx : y - x = (v - u) • (b - a) := by
      rw [← hv, ← hu, sub_smul]
      abel
    have hba : (v - u)⁻¹ • (y - x) = b - a := by
      rw [hyx, smul_smul, inv_mul_cancel₀ huv, one_smul]
    refine affineSpan_le.mpr ?_
    intro p hp
    rcases hp with rfl | rfl
    · refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨-u * (v - u)⁻¹, ?_⟩
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, mul_smul, hba, ← hu, neg_smul]
      abel
    · refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨(1 - u) * (v - u)⁻¹, ?_⟩
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, mul_smul, hba, ← hu, sub_smul, one_smul]
      abel

private lemma collinear_mem_affineSpan_of_ne {x y z : ℝ²}
    (hcol : Collinear ℝ ({x, y, z} : Set ℝ²)) (hxy : x ≠ y) :
    z ∈ affineSpan ℝ ({x, y} : Set ℝ²) := by
  obtain ⟨p₀, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hcol
  obtain ⟨rx, hrx⟩ := hv x (by simp)
  obtain ⟨ry, hry⟩ := hv y (by simp)
  obtain ⟨rz, hrz⟩ := hv z (by simp)
  rw [vadd_eq_add] at hrx hry hrz
  have hryx : ry - rx ≠ 0 := by
    intro h0
    have heq : rx = ry := by linarith
    apply hxy
    rw [hrx, hry, heq]
  have hyx : y - x = (ry - rx) • v := by
    rw [hrx, hry, sub_smul]
    abel
  have hv_eq : (ry - rx)⁻¹ • (y - x) = v := by
    rw [hyx, smul_smul, inv_mul_cancel₀ hryx, one_smul]
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨(rz - rx) * (ry - rx)⁻¹, ?_⟩
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, mul_smul, hv_eq, hrx, hrz, sub_smul]
  abel

theorem noncollinear_triangles_of_four_point_lines
    (T : Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²)) (ε : ℝ)
    (hF : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (hbig : ε * (T.card : ℝ) ^ 2 ≤ (F.card : ℝ)) :
    SimpleGraph.triangleRemovalBound ε * (T.card : ℝ) ^ 3 - 4 * (F.card : ℝ) ≤
      (((T.powersetCard 3).filter (fun s : Finset ℝ² =>
        ¬ Collinear ℝ (s : Set ℝ²) ∧
        ∀ x ∈ s, ∀ y ∈ s, x ≠ y → affineSpan ℝ ({x, y} : Set ℝ²) ∈ F)).card : ℝ) := by
  classical
  have hL_span : ∀ L ∈ F, ∃ a b : ℝ², affineSpan ℝ ({a, b} : Set ℝ²) = L := by
    intro L hL
    have hL' := hF L hL
    dsimp only [linesWithPointsFor] at hL'
    rcases hL'.1 with ⟨a, _, b, _, _, hEq⟩
    exact ⟨a, b, hEq⟩
  have hL_eq : ∀ L ∈ F, ∀ x y : ℝ², x ∈ L → y ∈ L → x ≠ y →
      affineSpan ℝ ({x, y} : Set ℝ²) = L := by
    intro L hL x y hx hy hxy
    obtain ⟨a, b, rfl⟩ := hL_span L hL
    exact eq_of_mem_line_of_ne hx hy hxy
  have hcard_sub : ∀ L ∈ F, (Finset.univ.filter (fun u : ↥T => (u : ℝ²) ∈ L)).card = 4 := by
    intro L hL
    have hL' := hF L hL
    dsimp only [linesWithPointsFor] at hL'
    have hncard : ((L : Set ℝ²) ∩ (T : Set ℝ²)).ncard = 4 := hL'.2
    have hfilt : ((T.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (T : Set ℝ²) := by
      ext p
      simp [and_comm]
    have hcardT : (T.filter (fun p => p ∈ L)).card = 4 := by
      rw [← Set.ncard_coe_finset, hfilt, hncard]
    have himg : (Finset.univ.filter (fun u : ↥T => (u : ℝ²) ∈ L)).image Subtype.val =
        T.filter (fun p => p ∈ L) := by
      ext p
      simp
      tauto
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg, hcardT]
  let G : SimpleGraph ↥T :=
    { Adj := fun u v => u ≠ v ∧ ∃ L ∈ F, (u : ℝ²) ∈ L ∧ (v : ℝ²) ∈ L
      symm := ⟨fun _ _ ⟨hne, L, hL, hu, hv⟩ => ⟨hne.symm, L, hL, hv, hu⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hex_tri : ∀ L : AffineSubspace ℝ ℝ², L ∈ F →
      ∃ t : Finset ↥T, t ⊆ Finset.univ.filter (fun u : ↥T => (u : ℝ²) ∈ L) ∧ t.card = 3 := by
    intro L hL
    exact Finset.exists_subset_card_eq (by rw [hcard_sub L hL]; decide)
  let tri : AffineSubspace ℝ ℝ² → Finset ↥T :=
    fun L => if hL : L ∈ F then (hex_tri L hL).choose else ∅
  have htri_sub : ∀ L ∈ F, tri L ⊆ Finset.univ.filter (fun u : ↥T => (u : ℝ²) ∈ L) := by
    intro L hL
    dsimp only [tri]
    rw [dif_pos hL]
    exact (hex_tri L hL).choose_spec.1
  have htri_card : ∀ L ∈ F, (tri L).card = 3 := by
    intro L hL
    dsimp only [tri]
    rw [dif_pos hL]
    exact (hex_tri L hL).choose_spec.2
  have htri_inj : Set.InjOn tri (F : Set (AffineSubspace ℝ ℝ²)) := by
    intro L₁ hL₁ L₂ hL₂ hEq
    have hcard1 : 1 < (tri L₁).card := by rw [htri_card L₁ hL₁]; decide
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcard1
    have hu1 : (u : ℝ²) ∈ L₁ := (Finset.mem_filter.mp (htri_sub L₁ hL₁ hu)).2
    have hv1 : (v : ℝ²) ∈ L₁ := (Finset.mem_filter.mp (htri_sub L₁ hL₁ hv)).2
    have hu2 : (u : ℝ²) ∈ L₂ := (Finset.mem_filter.mp (htri_sub L₂ hL₂ (hEq ▸ hu))).2
    have hv2 : (v : ℝ²) ∈ L₂ := (Finset.mem_filter.mp (htri_sub L₂ hL₂ (hEq ▸ hv))).2
    have hne : (u : ℝ²) ≠ (v : ℝ²) := Subtype.coe_ne_coe.mpr huv
    exact (hL_eq L₁ hL₁ _ _ hu1 hv1 hne).symm.trans (hL_eq L₂ hL₂ _ _ hu2 hv2 hne)
  let tris : Finset (Finset ↥T) := F.image tri
  have htris_sub : tris ⊆ G.cliqueFinset 3 := by
    intro t ht
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp ht
    rw [SimpleGraph.mem_cliqueFinset_iff]
    refine ⟨?_, htri_card L hL⟩
    intro u hu v hv huv
    exact ⟨huv, L, hL,
      (Finset.mem_filter.mp (htri_sub L hL hu)).2,
      (Finset.mem_filter.mp (htri_sub L hL hv)).2⟩
  have htris_pd : (tris : Set (Finset ↥T)).Pairwise
      (fun x y => ((x : Set ↥T) ∩ (y : Set ↥T)).Subsingleton) := by
    intro x hx y hy hxy
    obtain ⟨L₁, hL₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨L₂, hL₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have hLne : L₁ ≠ L₂ := fun h => hxy (congrArg tri h)
    intro u hu v hv
    by_contra huv
    have hne : (u : ℝ²) ≠ (v : ℝ²) := Subtype.coe_ne_coe.mpr huv
    have hu1 : (u : ℝ²) ∈ L₁ := (Finset.mem_filter.mp (htri_sub L₁ hL₁ hu.1)).2
    have hv1 : (v : ℝ²) ∈ L₁ := (Finset.mem_filter.mp (htri_sub L₁ hL₁ hv.1)).2
    have hu2 : (u : ℝ²) ∈ L₂ := (Finset.mem_filter.mp (htri_sub L₂ hL₂ hu.2)).2
    have hv2 : (v : ℝ²) ∈ L₂ := (Finset.mem_filter.mp (htri_sub L₂ hL₂ hv.2)).2
    exact hLne ((hL_eq L₁ hL₁ _ _ hu1 hv1 hne).symm.trans (hL_eq L₂ hL₂ _ _ hu2 hv2 hne))
  have htris_card : tris.card = F.card := Finset.card_image_of_injOn htri_inj
  have htris_big : ε * ((Fintype.card ↥T ^ 2 : ℕ) : ℝ) ≤ (tris.card : ℝ) := by
    rw [htris_card, Fintype.card_coe, Nat.cast_pow]
    exact hbig
  have hfar : G.FarFromTriangleFree ε :=
    SimpleGraph.farFromTriangleFree_of_disjoint_triangles tris htris_sub htris_pd htris_big
  have hcliques : SimpleGraph.triangleRemovalBound ε * (Fintype.card ↥T : ℝ) ^ 3 ≤
      ((G.cliqueFinset 3).card : ℝ) := hfar.le_card_cliqueFinset
  rw [Fintype.card_coe] at hcliques
  let colCliques : Finset (Finset ↥T) :=
    (G.cliqueFinset 3).filter (fun t => Collinear ℝ (Subtype.val '' (t : Set ↥T)))
  let propCliques : Finset (Finset ↥T) :=
    (G.cliqueFinset 3).filter (fun t => ¬ Collinear ℝ (Subtype.val '' (t : Set ↥T)))
  have hsplit : (G.cliqueFinset 3).card = colCliques.card + propCliques.card := by
    have hunion : G.cliqueFinset 3 = colCliques ∪ propCliques := by
      ext t
      simp only [Finset.mem_union, Finset.mem_filter, colCliques, propCliques]
      tauto
    have hdisj : Disjoint colCliques propCliques :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hcol_sub : colCliques ⊆
      F.biUnion (fun L => (Finset.univ.filter (fun u : ↥T => (u : ℝ²) ∈ L)).powersetCard 3) := by
    intro t ht
    have ht_clq : G.IsNClique 3 t := SimpleGraph.mem_cliqueFinset_iff.mp (Finset.mem_filter.mp ht).1
    have ht_col : Collinear ℝ (Subtype.val '' (t : Set ↥T)) := (Finset.mem_filter.mp ht).2
    have hcard1 : 1 < t.card := by rw [ht_clq.2]; decide
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcard1
    have hadj : G.Adj u v := ht_clq.1 hu hv huv
    obtain ⟨_, L, hL, huL, hvL⟩ := hadj
    have hne : (u : ℝ²) ≠ (v : ℝ²) := Subtype.coe_ne_coe.mpr huv
    have hL_uv : affineSpan ℝ ({(u : ℝ²), (v : ℝ²)} : Set ℝ²) = L := hL_eq L hL _ _ huL hvL hne
    refine Finset.mem_biUnion.mpr ⟨L, hL, Finset.mem_powersetCard.mpr ⟨?_, ht_clq.2⟩⟩
    intro w hw
    have hcol3 : Collinear ℝ ({(u : ℝ²), (v : ℝ²), (w : ℝ²)} : Set ℝ²) := by
      obtain ⟨p₀, dir, hdir⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp ht_col
      refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨p₀, dir, ?_⟩
      intro p hp
      rcases hp with rfl | rfl | rfl
      · exact hdir _ ⟨u, hu, rfl⟩
      · exact hdir _ ⟨v, hv, rfl⟩
      · exact hdir _ ⟨w, hw, rfl⟩
    have hwL : (w : ℝ²) ∈ L := by
      rw [← hL_uv]
      exact collinear_mem_affineSpan_of_ne hcol3 hne
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwL⟩
  have hcol_le : colCliques.card ≤ 4 * F.card := by
    calc colCliques.card
        ≤ (F.biUnion (fun L => (Finset.univ.filter (fun u : ↥T => (u : ℝ²) ∈ L)).powersetCard 3)).card :=
          Finset.card_le_card hcol_sub
      _ ≤ ∑ L ∈ F, ((Finset.univ.filter (fun u : ↥T => (u : ℝ²) ∈ L)).powersetCard 3).card :=
          Finset.card_biUnion_le
      _ = ∑ _L ∈ F, 4 := by
          refine Finset.sum_congr rfl fun L hL => ?_
          rw [Finset.card_powersetCard, hcard_sub L hL]
          norm_num
      _ = 4 * F.card := by simp [mul_comm]
  let out : Finset (Finset ℝ²) :=
    (T.powersetCard 3).filter (fun s : Finset ℝ² =>
      ¬ Collinear ℝ (s : Set ℝ²) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → affineSpan ℝ ({x, y} : Set ℝ²) ∈ F)
  let lift : Finset ↥T → Finset ℝ² := fun t => t.image Subtype.val
  have hlift_inj : Function.Injective lift := by
    intro t₁ t₂ hEq
    ext u
    have hmem : (u : ℝ²) ∈ lift t₁ ↔ (u : ℝ²) ∈ lift t₂ := by rw [hEq]
    simpa [lift] using hmem
  have hprop_sub : propCliques.image lift ⊆ out := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    have ht_clq : G.IsNClique 3 t := SimpleGraph.mem_cliqueFinset_iff.mp (Finset.mem_filter.mp ht).1
    have ht_ncol : ¬ Collinear ℝ (Subtype.val '' (t : Set ↥T)) := (Finset.mem_filter.mp ht).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · intro p hp
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp
      exact u.2
    · rw [Finset.card_image_of_injective _ Subtype.val_injective, ht_clq.2]
    · simpa [lift, Finset.coe_image] using ht_ncol
    · intro x hx y hy hxy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      have huv : u ≠ v := fun h => hxy (congrArg Subtype.val h)
      obtain ⟨_, L, hL, huL, hvL⟩ := ht_clq.1 hu hv huv
      rw [hL_eq L hL _ _ huL hvL hxy]
      exact hL
  have hprop_le : propCliques.card ≤ out.card := by
    rw [← Finset.card_image_of_injective propCliques hlift_inj]
    exact Finset.card_le_card hprop_sub
  have hsplitR : ((G.cliqueFinset 3).card : ℝ) = (colCliques.card : ℝ) + (propCliques.card : ℝ) := by
    exact_mod_cast hsplit
  have hcolR : (colCliques.card : ℝ) ≤ 4 * (F.card : ℝ) := by exact_mod_cast hcol_le
  have hpropR : (propCliques.card : ℝ) ≤ (out.card : ℝ) := by exact_mod_cast hprop_le
  change SimpleGraph.triangleRemovalBound ε * (T.card : ℝ) ^ 3 - 4 * (F.card : ℝ) ≤ (out.card : ℝ)
  linarith



end ConverseTriangles

namespace SiblingTriangleMomentHelpers

open EuclideanGeometry Finset
open scoped BigOperators Classical

private lemma sum_deg_eq_three_mul_card {U : Finset ℝ²} {Δ : Finset (Finset ℝ²)}
    (hsub : Δ ⊆ U.powersetCard 3) :
    ∑ v ∈ U, (Δ.filter (fun s => v ∈ s)).card = 3 * Δ.card := by
  have h1 : ∀ v ∈ U, (Δ.filter (fun s => v ∈ s)).card =
      ∑ s ∈ Δ, if v ∈ s then 1 else 0 := fun v _ => Finset.card_filter _ _
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ s ∈ Δ, (∑ v ∈ U, if v ∈ s then 1 else 0) = 3 := by
    intro s hs
    have hsU := Finset.mem_powersetCard.mp (hsub hs)
    rw [← Finset.card_filter]
    have heq : U.filter (fun v => v ∈ s) = s := by
      ext v
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hv => hsU.1 hv
    rw [heq, hsU.2]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

theorem h2_triangle_cs :
    ∀ (U : Finset ℝ²) (Δ : Finset (Finset ℝ²)),
      Δ ⊆ U.powersetCard 3 →
      9 * Δ.card ^ 2 ≤ U.card * ∑ v ∈ U, (Δ.filter (fun s => v ∈ s)).card ^ 2 := by
  intro U Δ hsub
  have hsum_nat := sum_deg_eq_three_mul_card hsub
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ))
    (fun v => ((Δ.filter (fun s => v ∈ s)).card : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsum : ∑ v ∈ U, ((Δ.filter (fun s => v ∈ s)).card : ℝ) = 3 * (Δ.card : ℝ) := by
    exact_mod_cast hsum_nat
  rw [hsum] at hcs
  have hreal : (9 * Δ.card ^ 2 : ℝ) ≤
      (U.card : ℝ) * ∑ v ∈ U, ((Δ.filter (fun s => v ∈ s)).card : ℝ) ^ 2 := by
    linarith
  exact_mod_cast hreal

end SiblingTriangleMomentHelpers

namespace PairEnergy
open EuclideanGeometry Finset
open scoped Classical BigOperators

theorem extract_carriers {T : Finset ℝ²} {E : Finset (Finset ℝ²)}
    (hE : E ⊆ T.powersetCard 2)
    (hsupport : ∀ e ∈ E, (T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))).card = 4) :
    ∃ F : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) ∧
      E.card ≤ 6 * F.card ∧ F.card ≤ T.card ^ 2 := by
  classical
  let carrier (e : Finset ℝ²) := affineSpan ℝ (e : Set ℝ²)
  let F := E.image carrier
  let support (L : AffineSubspace ℝ ℝ²) := T.filter fun z => z ∈ L
  have hs (L) (hL : L ∈ F) : (support L).card = 4 := by
    obtain ⟨e, he, rfl⟩ := mem_image.mp hL
    exact hsupport e he
  refine ⟨F, ?_, ?_, ?_⟩
  · intro L hL
    obtain ⟨e, he, rfl⟩ := mem_image.mp hL
    obtain ⟨hsub, htwo⟩ := mem_powersetCard.mp (hE he)
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp htwo
    refine ⟨⟨x, hsub (by simp), y, hsub (by simp), hxy, ?_⟩, ?_⟩
    · simp [carrier]
    · have hset : (↑(support (carrier {x,y})) : Set ℝ²) =
          (↑(carrier {x,y}) : Set ℝ²) ∩ (T : Set ℝ²) := by
        ext p
        simp [support, and_comm]
      rw [← hset, Set.ncard_coe_finset]
      exact hsupport _ he
  · have hcov : E ⊆ F.biUnion (fun L => (support L).powersetCard 2) := by
      intro e he
      obtain ⟨hsub,htwo⟩ := mem_powersetCard.mp (hE he)
      exact mem_biUnion.mpr ⟨carrier e,mem_image_of_mem _ he,mem_powersetCard.mpr
        ⟨fun x hx => mem_filter.mpr ⟨hsub hx,subset_affineSpan ℝ _ hx⟩,htwo⟩⟩
    calc
      E.card ≤ (F.biUnion (fun L => (support L).powersetCard 2)).card := card_le_card hcov
      _ ≤ ∑ L ∈ F, ((support L).powersetCard 2).card := card_biUnion_le
      _ = ∑ _L ∈ F, 6 := by
        apply sum_congr rfl
        intro L hL
        rw [card_powersetCard, hs L hL]
        decide
      _ = 6 * F.card := by simp [mul_comm]
  · calc
      F.card ≤ E.card := card_image_le
      _ ≤ (T.powersetCard 2).card := card_le_card hE
      _ ≤ T.card ^ 2 := by rw [card_powersetCard]; exact Nat.choose_le_pow _ _

theorem dense_pairs_force_energy :
    ∀ s : ℕ, 0 < s → ∃ c : ℕ, 0 < c ∧ ∃ N : ℕ,
      ∀ T : Finset ℝ², N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
      ∀ E ⊆ T.powersetCard 2,
        (∀ e ∈ E, (T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))).card = 4) →
        T.card^2 ≤ s * E.card →
        ∃ D ⊆ T.powersetCard 3,
          (∀ e ∈ D, ¬ Collinear ℝ (e : Set ℝ²) ∧
            ∀ x ∈ e, ∀ y ∈ e, x ≠ y → line[ℝ,x,y] ∈ linesWithPointsFor 4 (T : Set ℝ²)) ∧
          9 * T.card^5 ≤ c^2 * ∑ v ∈ T, (D.filter (v ∈ ·)).card^2 := by
  intro s hs
  let ε := 1 / (6 * (s : ℝ))
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hε : 0 < ε := by dsimp [ε]; positivity
  let δ := SimpleGraph.triangleRemovalBound ε
  have hδ : 0 < δ := SimpleGraph.triangleRemovalBound_pos hε
  obtain ⟨c,hc'⟩ := exists_nat_gt (2 / δ)
  have hcR : 0 < (c : ℝ) := (div_pos (by norm_num) hδ).trans hc'
  have hc : 0 < c := by exact_mod_cast hcR
  have h2 : 2 < (c : ℝ)*δ := (div_lt_iff₀ hδ).mp hc'
  refine ⟨c, hc, 4*c+1, ?_⟩
  intro T hn _hcap E hE hsupport hmass
  obtain ⟨F,hF,hEF,hFT⟩ := extract_carriers hE hsupport
  have hdense : T.card^2 ≤ (6*s)*F.card := by
    simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using
      hmass.trans (Nat.mul_le_mul_left s hEF)
  have hdenseR : (T.card:ℝ)^2 ≤ (6*(s:ℝ))*(F.card:ℝ) := by exact_mod_cast hdense
  have hbig : ε*(T.card:ℝ)^2 ≤ F.card := by
    dsimp [ε]
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity : 0 < 6*(s:ℝ)), mul_comm]
    exact hdenseR
  let D := (T.powersetCard 3).filter (fun e : Finset ℝ² => ¬ Collinear ℝ (e:Set ℝ²) ∧
    ∀ x ∈ e, ∀ y ∈ e, x ≠ y → line[ℝ,x,y] ∈ F)
  have htri : δ*(T.card:ℝ)^3 - 4*(F.card:ℝ) ≤ D.card :=
    ConverseTriangles.noncollinear_triangles_of_four_point_lines T F ε hF hbig
  have hsub : D ⊆ T.powersetCard 3 := filter_subset _ _
  refine ⟨D,hsub,?_,?_⟩
  · intro e he
    obtain ⟨_,hnc,hl⟩ := mem_filter.mp he
    exact ⟨hnc,fun x hx y hy hxy => hF _ (hl x hx y hy hxy)⟩
  · have hFR : (F.card:ℝ) ≤ (T.card:ℝ)^2 := by exact_mod_cast hFT
    have hn' : 4*(c:ℝ) < (T.card:ℝ) := by exact_mod_cast (show 4*c < T.card by omega)
    have hnR : 0 < (T.card:ℝ) := by linarith
    have hp : 4*(c:ℝ)*(F.card:ℝ) ≤ (T.card:ℝ)^3 := calc
      _ ≤ 4*(c:ℝ)*(T.card:ℝ)^2 := mul_le_mul_of_nonneg_left hFR (by positivity)
      _ ≤ (T.card:ℝ)*(T.card:ℝ)^2 := mul_le_mul_of_nonneg_right hn'.le (sq_nonneg _)
      _ = _ := by ring
    have hDmassR : (T.card:ℝ)^3 ≤ (c:ℝ)*D.card := by
      nlinarith only [mul_lt_mul_of_pos_right h2 (pow_pos hnR 3),
        mul_le_mul_of_nonneg_left htri hcR.le,hp]
    have hDmass : T.card^3 ≤ c*D.card := by exact_mod_cast hDmassR
    have hcs := SiblingTriangleMomentHelpers.h2_triangle_cs T D hsub
    apply Nat.le_of_mul_le_mul_left (c := T.card)
    · calc
        T.card*(9*T.card^5) = 9*(T.card^3)^2 := by ring
        _ ≤ 9*(c*D.card)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hDmass 2)
        _ = c^2*(9*D.card^2) := by ring
        _ ≤ c^2*(T.card*∑ v ∈ T, (D.filter (v ∈ ·)).card^2) := Nat.mul_le_mul_left _ hcs
        _ = _ := by ring
    · omega

end PairEnergy
namespace LayerSelection
open Finset
open scoped Classical BigOperators
theorem popular_rows {α β : Type*} (A : Finset α) (Q : Finset β) (f : α → Finset β) {K : ℕ}
    (hQ : 0 < Q.card) (hsub : ∀ e ∈ A, f e ⊆ Q)
    (hm : A.card*Q.card ≤ K*∑ e ∈ A, (f e).card) :
    A.card ≤ 2*K*(A.filter fun e => Q.card ≤ 2*K*(f e).card).card := by
  classical
  let H := A.filter fun e => Q.card ≤ 2*K*(f e).card
  let L := A.filter fun e => ¬ Q.card ≤ 2*K*(f e).card
  have hsplit : (∑ e ∈ H, 2*K*(f e).card) + (∑ e ∈ L, 2*K*(f e).card) =
      ∑ e ∈ A, 2*K*(f e).card := sum_filter_add_sum_filter_not _ _ _
  have hhi : (∑ e ∈ H, 2*K*(f e).card) ≤ H.card*(2*K*Q.card) := by
    calc
      _ ≤ ∑ _ ∈ H, 2*K*Q.card := sum_le_sum fun e he =>
        Nat.mul_le_mul_left _ (card_le_card (hsub e (mem_filter.mp he).1))
      _ = _ := by simp
  have hlo : (∑ e ∈ L, 2*K*(f e).card) ≤ A.card*Q.card := by
    calc
      _ ≤ ∑ _ ∈ L, Q.card := sum_le_sum fun e he => le_of_lt (lt_of_not_ge (mem_filter.mp he).2)
      _ = L.card*Q.card := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card (show L ⊆ A from filter_subset ..))
  have hsum : 2*(A.card*Q.card) ≤ ∑ e ∈ A, 2*K*(f e).card := by
    rw [← mul_sum, mul_assoc]
    exact Nat.mul_le_mul_left 2 hm
  rw [← hsplit] at hsum
  have hall := hsum.trans (Nat.add_le_add hhi hlo)
  apply Nat.le_of_mul_le_mul_right (c := Q.card) _ hQ
  change A.card*Q.card ≤ (2*K*H.card)*Q.card
  nlinarith only [hall]


end LayerSelection
namespace ExceptionalConverse
open EuclideanGeometry Finset Filter Asymptotics
open scoped Classical
def FewFourLines : Prop := ∀ s : ℕ, 0 < s → ∃ N : ℕ, ∀ T : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → s*(linesWithPointsFor 4 (T : Set ℝ²)).ncard < T.card^2


theorem few_implies_original (gap : FewFourLines) : type_of% @Erdos101.erdos_101 := by
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨s,hinv⟩ := exists_nat_gt (1/ε)
  have hsR : (0:ℝ) < s := (one_div_pos.mpr hε).trans hinv
  have hs := Nat.cast_pos.mp hsR
  have prod : 1 ≤ ε*s := by simpa [mul_comm] using ((div_lt_iff₀ hε).mp hinv).le
  obtain ⟨N,hN⟩ := gap s hs
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have upper : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε*(n:ℝ)^2⌋₊ := by
    apply csSup_le'
    rintro _ ⟨U,hcard,hfin,hcap,rfl⟩
    let T := hfin.toFinset
    have he : (T:Set ℝ²) = U := hfin.coe_toFinset
    have hc : T.card = n := (Set.ncard_eq_toFinset_card U hfin).symm.trans hcard
    have hraw := hN T (hc ▸ hn) (he ▸ hcap)
    have hnat : s*(linesWithPointsFor 4 U).ncard < n^2 := by simpa only [he,hc] using hraw
    have hreal : (s:ℝ)*(linesWithPointsFor 4 U).ncard ≤ (n:ℝ)^2 := by exact_mod_cast hnat.le
    apply Nat.le_floor
    apply le_of_mul_le_mul_left (a := (s:ℝ)) _ hsR
    calc
      _ ≤ (n:ℝ)^2 := hreal
      _ = 1*(n:ℝ)^2 := (one_mul _).symm
      _ ≤ (ε*s)*(n:ℝ)^2 := mul_le_mul_of_nonneg_right prod (sq_nonneg _)
      _ = _ := by ring
  exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg hε.le (sq_nonneg _)))


theorem four_count_le_max (T : Finset ℝ²) (hcap : NonCollinearFor 5 (T : Set ℝ²)) :
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ Erdos101.numLinesWithFourPointMax T.card := by
  apply le_csSup
  · refine ⟨T.card^2,?_⟩
    rintro _ ⟨U,hn,hfin,_,rfl⟩
    let S := hfin.toFinset
    have he : (S : Set ℝ²) = U := hfin.coe_toFinset
    have hsize : S.card = T.card := (Set.ncard_eq_toFinset_card U hfin).symm.trans hn
    have hf := OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4.four_lines_finite S
    have hb := OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4.pair_bound (S := S) (A := hf.toFinset)
      (fun L hL => hf.mem_toFinset.mp hL)
    have hsq := Nat.mul_le_mul_left S.card (Nat.sub_le S.card 1)
    rw [← sq,hsize] at hsq
    rw [← Set.ncard_eq_toFinset_card _ hf,he,hsize] at hb
    omega
  · exact ⟨(T : Set ℝ²),Set.ncard_coe_finset _,T.finite_toSet,hcap,rfl⟩

theorem original_implies_few (ho : type_of% @Erdos101.erdos_101) : FewFourLines := by
  intro s hs
  have hsR : (0:ℝ)<s := by exact_mod_cast hs
  have hε : 0 < (1/(2*(s:ℝ))) := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ho.bound hε)
  refine ⟨max N 1,?_⟩
  intro T hlarge hcap
  have h := hN T.card ((le_max_left ..).trans hlarge)
  change ‖(Erdos101.numLinesWithFourPointMax T.card : ℝ)‖ ≤ 1/(2*(s:ℝ))*‖(T.card:ℝ)^2‖ at h
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _),one_div_mul_eq_div] at h
  have hle : ((linesWithPointsFor 4 (T:Set ℝ²)).ncard : ℝ) ≤ Erdos101.numLinesWithFourPointMax T.card :=
    by exact_mod_cast four_count_le_max T hcap
  have hsmall := (le_div_iff₀ (show 0 < 2*(s:ℝ) by positivity)).mp (hle.trans h)
  have hnR : (0:ℝ)<T.card := by exact_mod_cast (show 0 < T.card by omega)
  have hfinal : (s:ℝ)*(linesWithPointsFor 4 (T:Set ℝ²)).ncard < (T.card:ℝ)^2 := by
    nlinarith only [hsmall,sq_pos_of_pos hnR]
  exact_mod_cast hfinal


end ExceptionalConverse
namespace CommonNeighbors
open EuclideanGeometry Finset
open scoped BigOperators Classical
open OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3
noncomputable section


def pairs (T : Finset ℝ²) : Finset (Finset ℝ²) :=
  (T.powersetCard 2).filter fun (e : Finset ℝ²) => (T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))).card=4

def common (T e : Finset ℝ²) : Finset ℝ² :=
  (T \ e).filter fun v => ∀ x ∈ e, line[ℝ,v,x] ∈ linesWithPointsFor 4 (T : Set ℝ²)

def heavy (T : Finset ℝ²) (K : ℕ) :=
  (pairs T).filter fun e => T.card ≤ K*(common T e).card


/-- The sum of common-neighbor counts dominates the normalized quintic
triangle energy. A root witnessing a triangle is distinct from the two
endpoints and has four-point spokes to both. -/
theorem common_mass_of_energy {T : Finset ℝ²} {D : Finset (Finset ℝ²)} {c : ℕ}
    (hn : 0 < T.card) (hD : D ⊆ T.powersetCard 3)
    (htri : ∀ e ∈ D, ¬ Collinear ℝ (e : Set ℝ²) ∧
      ∀ x ∈ e, ∀ y ∈ e, x ≠ y → line[ℝ,x,y] ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (henergy : 9*T.card^5 ≤ c^2*∑ v ∈ T, (D.filter (v ∈ ·)).card^2) :
    9*T.card^3 ≤ c^2*∑ e ∈ pairs T, (common T e).card := by
  let rel (v : ℝ²) (e : Finset ℝ²) := v ∈ common T e
  have hp : (pairs T).card ≤ T.card^2 := calc
    _ ≤ (T.powersetCard 2).card := card_le_card (filter_subset ..)
    _ = T.card.choose 2 := card_powersetCard ..
    _ ≤ _ := Nat.choose_le_pow .. 
  have hlink v (hv : v ∈ T) : ((D.filter (v ∈ ·)).image (·.erase v)) ⊆ bipartiteAbove rel (pairs T) v := by
    intro e he
    have hep := (link_uniform hD v).trans (powersetCard_mono (erase_subset ..)) he
    obtain ⟨s,hs,hes⟩ := mem_image.mp he
    obtain ⟨hsD,hvs⟩ := mem_filter.mp hs
    have hnot : v ∉ e := hes ▸ notMem_erase v s
    have hinsert : insert v e = s := by rw [← hes,insert_erase hvs]
    have hline := (htri (insert v e) (hinsert ▸ hsD)).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hep,?_⟩,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv,hnot⟩,?_⟩⟩
    · obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hep).2
      have hl := hline x (by simp) y (by simp) hxy
      have hset : (↑(T.filter (fun z => z ∈ line[ℝ,x,y])) : Set ℝ²) =
          (line[ℝ,x,y] : Set ℝ²) ∩ (T : Set ℝ²) := by ext z; simp [and_comm]
      have hfour := hl.2
      rw [← hset,Set.ncard_coe_finset] at hfour
      simpa only [coe_pair] using hfour
    · intro x hx
      exact hline v (mem_insert_self ..) x (mem_insert_of_mem hx) (fun h => hnot (h ▸ hx))
  have hbelow (e : Finset ℝ²) : bipartiteBelow rel T e = common T e := by
    ext v
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp h).1).1,h⟩⟩
  have hm : (∑ v ∈ T, (D.filter (v ∈ ·)).card^2) ≤
      T.card^2*∑ e ∈ pairs T, (common T e).card := by
    have hs := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := T) (t := pairs T) rel
    simp only [hbelow] at hs
    rw [← hs,mul_sum]
    apply sum_le_sum
    intro v hv
    rw [← card_link,sq]
    have h := card_le_card (hlink v hv)
    exact Nat.mul_le_mul (h.trans ((card_le_card (filter_subset ..)).trans hp)) h
  apply Nat.le_of_mul_le_mul_left (c := T.card^2) _ (pow_pos hn _)
  calc
    _ = 9*T.card^5 := by ring
    _ ≤ _ := henergy
    _ ≤ _ := Nat.mul_le_mul_left _ hm
    _ = _ := by ring

/-- A dense set of opposite pairs yields quadratically many opposite pairs
with a linear number of common neighbors. All constants depend only on s. -/
theorem dense_pairs_force_quadratically_many (s : ℕ) (hs : 0 < s) :
    ∃ q : ℕ, 0 < q ∧ ∃ N : ℕ, ∀ T : Finset ℝ²,
      N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) → T.card^2 ≤ s*(pairs T).card →
      T.card^2 ≤ (s*q)*(heavy T q).card := by
  obtain ⟨c,hc,N,hN⟩ := PairEnergy.dense_pairs_force_energy s hs
  refine ⟨2*c^2,by positivity,max 1 N,?_⟩
  intro T hn hcap hsize
  have hn' : 0 < T.card := (le_max_left ..).trans hn
  obtain ⟨D,hD,htri,henergy⟩ := hN T ((le_max_right ..).trans hn) hcap (pairs T)
    (filter_subset ..) (fun _ he => (mem_filter.mp he).2) hsize
  have hm := common_mass_of_energy hn' hD htri henergy
  have hpair : (pairs T).card ≤ T.card^2 := calc
    _ ≤ (T.powersetCard 2).card := card_le_card (filter_subset ..)
    _ = T.card.choose 2 := card_powersetCard ..
    _ ≤ _ := Nat.choose_le_pow ..
  have hmass : (pairs T).card*T.card ≤ c^2*∑ e ∈ pairs T, (common T e).card := calc
    _ ≤ T.card^2*T.card := Nat.mul_le_mul_right _ hpair
    _ ≤ 9*T.card^3 := by ring_nf; omega
    _ ≤ _ := hm
  have h := LayerSelection.popular_rows (pairs T) T (common T) hn'
    (fun _ _ => (filter_subset ..).trans sdiff_subset) hmass
  change (pairs T).card ≤ 2*c^2*(heavy T (2*c^2)).card at h
  simpa only [mul_assoc] using hsize.trans (Nat.mul_le_mul_left s h)

/-- Uniform little-o in the number of vertices for each fixed positive
reciprocal codegree cutoff, with both comparisons stated over naturals. -/
def quadraticCounts : Prop :=
  ∀ q : ℕ, 0 < q → ∀ b : ℕ, 0 < b → ∃ N : ℕ, ∀ T : Finset ℝ²,
    N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) → b*(heavy T q).card < T.card^2


theorem line_count_le_pairs (T : Finset ℝ²) :
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ (pairs T).card := by
  let carrier (e : Finset ℝ²) := affineSpan ℝ (e : Set ℝ²)
  have hf := OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4.four_lines_finite T
  rw [Set.ncard_eq_toFinset_card _ hf]
  apply le_trans _ (Finset.card_image_le (s := pairs T) (f := carrier))
  apply Finset.card_le_card
  intro L hL
  have hr := hf.mem_toFinset.mp hL
  obtain ⟨x,hx,y,hy,hxy,rfl⟩ := hr.1
  refine Finset.mem_image.mpr ⟨{x,y}, Finset.mem_filter.mpr ⟨?_,?_⟩, ?_⟩
  · refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hxy⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with h | h
    · exact h ▸ hx
    · exact (Finset.mem_singleton.mp h) ▸ hy
  · simpa only [Finset.coe_pair] using
      OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4.four_points_card hr
  · simp [carrier]

theorem quadraticCounts_iff_original : quadraticCounts ↔ type_of% @Erdos101.erdos_101 := by
  constructor
  · intro hh
    apply ExceptionalConverse.few_implies_original
    intro s hs
    obtain ⟨q,hq,N,hN⟩ := dense_pairs_force_quadratically_many s hs
    obtain ⟨M,hM⟩ := hh q hq (s*q) (Nat.mul_pos hs hq)
    refine ⟨max M N,?_⟩
    intro T hn hcap
    by_contra! hlarge
    have hmass := hlarge.trans (Nat.mul_le_mul_left s (line_count_le_pairs T))
    exact (hM T ((le_max_left ..).trans hn) hcap).not_ge
      (hN T ((le_max_right ..).trans hn) hcap hmass)

  · intro ho q _ b hb
    obtain ⟨N,hN⟩ := ExceptionalConverse.original_implies_few ho (b*6) (Nat.mul_pos hb (by decide))
    refine ⟨N,?_⟩
    intro T hn hcap
    have hsub : heavy T q ⊆ pairs T := filter_subset .. 
    obtain ⟨F,hF,hmass,_⟩ := PairEnergy.extract_carriers (hsub.trans (filter_subset ..))
      (fun e he => (mem_filter.mp (hsub he)).2)
    have hf := OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4.four_lines_finite T
    have hline : F.card ≤ (linesWithPointsFor 4 (T : Set ℝ²)).ncard := by
      rw [Set.ncard_eq_toFinset_card _ hf]
      exact card_le_card (fun L hL => hf.mem_toFinset.mpr (hF L hL))
    calc
      _ ≤ b*(6*F.card) := Nat.mul_le_mul_left b hmass
      _ ≤ (b*6)*(linesWithPointsFor 4 (T : Set ℝ²)).ncard := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hline)
      _ < _ := hN T hn hcap

/-- info: 'CommonNeighbors.quadraticCounts_iff_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms quadraticCounts_iff_original
end
end CommonNeighbors
