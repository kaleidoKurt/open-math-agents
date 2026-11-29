import Mathlib

/-! Whole-edge pruning and the fractional Sylvester–Gallai condition.

The whole-support potential used below generalizes the planar proofs by @SlipstreamAI
(Erdos101.erdos_101.R3.H1) and @Narden91 (Erdos101.erdos_101.R2.H1.R1.H1.R4)
to arbitrary indexed subfamilies and arbitrary ambient dimension. -/

namespace FourLineCore
open Finset
open scoped Classical
noncomputable section

variable {α β : Type*}

/-- Keep an induced family with minimum degree at least t. The loss of whole
edges is at most t times the number of removed vertices. -/
theorem prune (X : Finset α) (E : Finset β) (support : β → Finset α)
    (hs : ∀ e ∈ E, support e ⊆ X) (t : ℝ) :
    ∃ W ⊆ X, ∃ A : Finset β, A = E.filter (fun e => support e ⊆ W) ∧
      E.card - t * ((X.card:ℝ) - W.card) ≤ A.card ∧
      ∀ x ∈ W, t ≤ ((A.filter fun e => x ∈ support e).card : ℝ) := by
  classical
  let kept := fun W : Finset α => E.filter (fun e => support e ⊆ W)
  let score := fun W : Finset α => ((kept W).card : ℝ) - t * W.card
  obtain ⟨W,hW,hmax⟩ := X.powerset.exists_max_image score ⟨X,mem_powerset.mpr Subset.rfl⟩
  have hWX := mem_powerset.mp hW
  have hself : kept X = E := filter_eq_self.mpr hs
  refine ⟨W,hWX,kept W,rfl,?_,?_⟩
  · have h := hmax X (mem_powerset.mpr Subset.rfl)
    simp only [score,hself] at h
    linarith
  · intro x hx
    have h := hmax (W.erase x) (mem_powerset.mpr ((erase_subset x W).trans hWX))
    have hdel : (kept W).filter (fun e => x ∉ support e) = kept (W.erase x) := by
      ext e
      simp [kept, subset_erase, and_assoc]
    have hsplit := (kept W).card_filter_add_card_filter_not fun e => x ∈ support e
    rw [hdel] at hsplit
    have hsplit' : (((kept W).filter fun e => x ∈ support e).card : ℝ) +
        (kept (W.erase x)).card = (kept W).card := by exact_mod_cast hsplit
    have hsize : ((W.erase x).card : ℝ) + 1 = W.card := by exact_mod_cast card_erase_add_one hx
    change (kept (W.erase x)).card - t * ((W.erase x).card : ℝ) ≤
      (kept W).card - t * (W.card : ℝ) at h
    nlinarith only [h, hsplit', congrArg (fun a : ℝ => t*a) hsize]

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

/-- The remaining points joined to x by a line with a third point of W. -/
def specialNeighbors (W : Finset P) (x : P) : Finset P :=
  (W.erase x).filter (fun y => ∃ z ∈ W, z ≠ x ∧ z ≠ y ∧ z ∈ line[ℝ,x,y])

/-- Each retained four-point line through x contributes three distinct
remaining points to the fractional Sylvester–Gallai count. -/
theorem three_neighbors (W : Finset P) (A : Finset (AffineSubspace ℝ P))
    (hl : ∀ L ∈ A, ∃ a b : P, L = line[ℝ,a,b])
    (hfour : ∀ L ∈ A, (W.filter (·∈L)).card = 4) {x : P} (hx : x∈W) :
    3 * (A.filter (fun L => x∈L)).card ≤ (specialNeighbors W x).card := by
  classical
  let pencil := A.filter (fun L => x∈L)
  let others := fun L : AffineSubspace ℝ P => (W.filter (·∈L)).erase x
  have hline {L : AffineSubspace ℝ P} (hL : L∈pencil) {y : P}
      (hyL : y∈L) (hy : y≠x) : line[ℝ,x,y] = L := by
    obtain ⟨a,b,hab⟩ := hl L (mem_filter.mp hL).1
    have hxL := (mem_filter.mp hL).2
    rw [hab] at hxL hyL ⊢
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hxL hyL hy.symm
  have hdisj : Set.PairwiseDisjoint (pencil:Set (AffineSubspace ℝ P)) others := by
    intro L hL M hM hne
    apply Finset.disjoint_left.mpr
    intro y hyL hyM
    obtain ⟨hy,hyL'⟩ := mem_erase.mp hyL
    exact hne ((hline hL (mem_filter.mp hyL').2 hy).symm.trans
      (hline hM (mem_filter.mp (mem_erase.mp hyM).2).2 hy))
  have hsize (L) (hL : L∈pencil) : (others L).card = 3 := by
    obtain ⟨hLA,hxL⟩ := mem_filter.mp hL
    simp [others,card_erase_of_mem (mem_filter.mpr ⟨hx,hxL⟩),hfour L hLA]
  have hsub : pencil.biUnion others ⊆ specialNeighbors W x := by
    intro y hy
    obtain ⟨L,hL,hyL⟩ := mem_biUnion.mp hy
    obtain ⟨hyx,hyF⟩ := mem_erase.mp hyL
    obtain ⟨hyW,hyL'⟩ := mem_filter.mp hyF
    have hpos : 0 < ((others L).erase y).card := by rw [card_erase_of_mem hyL,hsize L hL]; decide
    obtain ⟨z,hz⟩ := card_pos.mp hpos
    obtain ⟨hzy,hzO⟩ := mem_erase.mp hz
    obtain ⟨hzx,hzF⟩ := mem_erase.mp hzO
    obtain ⟨hzW,hzL⟩ := mem_filter.mp hzF
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hyx,hyW⟩,
      z,hzW,hzx,hzy,(hline hL hyL' hyx).symm ▸ hzL⟩
  calc 3 * pencil.card = ∑ L ∈ pencil, (others L).card := by
         simp [sum_congr rfl hsize,mul_comm]
       _ = (pencil.biUnion others).card := (card_biUnion hdisj).symm
       _ ≤ _ := card_le_card hsub

/-- From c n² qualifying four-lines, keep at least half of the selected
lines, every original mark on each, and minimum degree c n/2. The neighbor
count is normalized by the original n. -/
theorem dense_four_lines (X : Finset P) (hX : X.Nonempty) (L : Finset (AffineSubspace ℝ P))
    (hl : ∀ l ∈ L, ∃ a b : P, l = line[ℝ,a,b])
    (hfour : ∀ l ∈ L, (X.filter (·∈l)).card = 4)
    (c : ℝ) (hc : 0<c) (hd : c*(X.card : ℝ)^2 ≤ L.card) :
    ∃ W ⊆ X, W.Nonempty ∧ ∃ A ⊆ L,
      (L.card : ℝ)/2 ≤ A.card ∧
      (∀ l ∈ A, W.filter (·∈l) = X.filter (·∈l)) ∧
      (∀ x ∈ W, c*X.card/2 ≤ ((A.filter (fun l => x∈l)).card : ℝ) ∧
        3*c*X.card/2 ≤ ((specialNeighbors W x).card : ℝ)) := by
  classical
  let support := fun l : AffineSubspace ℝ P => X.filter (·∈l)
  obtain ⟨W,hWX,A,hA,hedges,hdegree⟩ := prune X L support (fun _ _ => filter_subset ..) (c*X.card/2)
  have hAL : A ⊆ L := hA ▸ filter_subset ..
  have hwhole (l) (hl : l∈A) : W.filter (·∈l) = X.filter (·∈l) := by
    have hmem : l ∈ L.filter (fun e => support e ⊆ W) := hA ▸ hl
    have hinc := (mem_filter.mp hmem).2
    ext x
    exact ⟨fun h => mem_filter.mpr ⟨hWX (mem_filter.mp h).1,(mem_filter.mp h).2⟩,
      fun h => mem_filter.mpr ⟨hinc h,(mem_filter.mp h).2⟩⟩
  have hXpos : (0:ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hhalf : (L.card : ℝ)/2 ≤ A.card := by
    nlinarith only [hedges, hd, mul_nonneg (mul_nonneg hc.le hXpos.le) (Nat.cast_nonneg W.card)]
  have hApos : (0:ℝ) < A.card := by nlinarith only [hhalf,hd,mul_pos hc (sq_pos_of_pos hXpos)]
  obtain ⟨l,hlA⟩ := card_pos.mp (show 0 < A.card by exact_mod_cast hApos)
  have hlW : 0 < (W.filter (·∈l)).card := by rw [hwhole l hlA,hfour l (hAL hlA)]; decide
  have hW := (card_pos.mp hlW).mono (filter_subset ..)
  refine ⟨W,hWX,hW,A,hAL,hhalf,hwhole,?_⟩
  intro x hx
  have hdeg := hdegree x hx
  have hcard : A.filter (fun e => x∈support e) = A.filter (fun e => x∈e) := by
    ext e
    simp [support,hWX hx]
  rw [hcard] at hdeg
  have hN := three_neighbors W A (fun l hlA => hl l (hAL hlA))
    (fun l hlA => (congrArg card (hwhole l hlA)).trans (hfour l (hAL hlA))) hx
  have hNR : (3:ℝ) * (A.filter (fun e => x∈e)).card ≤ (specialNeighbors W x).card := by
    exact_mod_cast hN
  exact ⟨hdeg,by linarith⟩

/-- A finite family of vectors with real coordinates has the same linear
independence after its coordinates are included in the complex numbers. -/
theorem linearIndependent_complex_iff {i k : Type*} [Fintype i] (v : i → k → ℝ) :
    LinearIndependent ℂ (fun a j => (v a j : ℂ)) ↔ LinearIndependent ℝ v := by
  classical
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  constructor
  · intro h g hg a
    have hh : ∑ b, (g b : ℂ) • (fun j => (v b j : ℂ)) = 0 := by
      ext j
      have eq := congrFun hg j
      simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using
        congrArg (fun r : ℝ => (r:ℂ)) eq
    exact_mod_cast h _ hh a
  · intro h g hg a
    have hre : ∑ b, (g b).re • v b = 0 := by
      ext j
      have eq := congrFun hg j
      simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Complex.mul_re] using
        congrArg Complex.re eq
    have him : ∑ b, (g b).im • v b = 0 := by
      ext j
      have eq := congrFun hg j
      simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Complex.mul_im] using
        congrArg Complex.im eq
    exact Complex.ext (h _ hre a) (h _ him a)

/-- Consequently a finite nonempty tuple of real points is affinely
independent over ℝ exactly when its complex coordinate image is over ℂ. -/
theorem affineIndependent_complex_iff {i k : Type*} [Fintype i] (a₀ : i) (p : i → k → ℝ) :
    AffineIndependent ℂ (fun a j => (p a j : ℂ)) ↔ AffineIndependent ℝ p := by
  classical
  rw [affineIndependent_iff_linearIndependent_vsub ℝ p a₀,
    affineIndependent_iff_linearIndependent_vsub ℂ _ a₀]
  have heq : (fun a : {a // a ≠ a₀} =>
      (fun j => (p a j : ℂ)) -ᵥ (fun j => (p a₀ j : ℂ))) =
      (fun (a : {a // a ≠ a₀}) j => ((p a j - p a₀ j : ℝ) : ℂ)) := by
    funext a j
    simp [vsub_eq_sub]
  rw [heq]
  exact linearIndependent_complex_iff (fun a : {a // a ≠ a₀} => p a - p a₀)

/-- info: 'FourLineCore.prune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prune

/-- info: 'FourLineCore.dense_four_lines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dense_four_lines

/-- info: 'FourLineCore.affineIndependent_complex_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affineIndependent_complex_iff

end
end FourLineCore
