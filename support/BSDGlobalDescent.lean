import FormalConjecturesForMathlib.AlgebraicGeometry.EllipticCurve.TateShafarevich
import Mathlib

/-! First continuous cohomology of a compact group with discrete coefficients
is torsion. The cardinal of the image of any representing inhomogeneous cocycle
annihilates its class. The finite-orbit argument appears in @carterleffen's
ShaTorsion sketch in the merged WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H1
proof. The degree-one evaluations and coboundary construction below adapt its
DegreeOne block. The finite permutation and its application here are new Lean
proofs. -/

namespace BSDCompactH1Torsion

open scoped BigOperators
open CategoryTheory Limits ContinuousCohomology TopRep

/-- Summation over the affine orbit of the cocycle turns its image
cardinality multiple into a coboundary, with witness minus the orbit sum. -/
theorem principal_of_finite_range {G M : Type*} [Group G] [AddCommGroup M]
    (ρ : G → M →+ M) (z : G → M) (hz : ∀ g h, z (g * h) = z g + ρ g (z h))
    (hfin : (Set.range z).Finite) :
    ∃ a : M, ∀ g, Nat.card (Set.range z) • z g = ρ g a - a := by
  classical
  let S := Set.range z
  let : Fintype S := hfin.fintype
  refine ⟨-(∑ t : S, t.val), fun g ↦ ?_⟩
  let T (t : S) : S := ⟨z g + ρ g t.val, by
    obtain ⟨h, hh⟩ := t.property
    exact ⟨g * h, by rw [hz, hh]⟩⟩
  have sur : Function.Surjective T := by
    rintro ⟨x, h, rfl⟩
    refine ⟨⟨z (g⁻¹ * h), Set.mem_range_self _⟩, Subtype.ext ?_⟩
    change z g + ρ g (z (g⁻¹ * h)) = z h
    rw [← hz, mul_inv_cancel_left]
  have perm : (∑ t : S, (z g + ρ g t.val)) = ∑ t : S, t.val :=
    Fintype.sum_bijective T ⟨Finite.injective_iff_surjective.mpr sur, sur⟩ _ _ (fun _ ↦ rfl)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ← map_sum, ← Nat.card_eq_fintype_card] at perm
  rw [map_neg]
  linear_combination (norm := abel) perm

section Cohomology

variable {k G : Type*} [Ring k] [TopologicalSpace k] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (X : TopRep k G)

/-- The map from a homogeneous cycle to its inhomogeneous representative. -/
noncomputable def representative (z : cocycles X 1) : C(G, X) :=
  ((homogeneousCochains X).iCycles 1 z).1 1

private theorem rep_surjective : Function.Surjective (π X 1) := by
  let K := homogeneousCochains X
  let h₁ := K.homologyIsCokernel 0 1 (by simp)
  let h₂ := TopModuleCat.isColimitCoker (K.toCycles 0 1)
  let e := IsColimit.coconePointUniqueUpToIso h₁ h₂
  have he : K.homologyπ 1 ≫ e.hom = TopModuleCat.cokerπ (K.toCycles 0 1) :=
    IsColimit.comp_coconePointUniqueUpToIso_hom h₁ h₂ WalkingParallelPair.one
  intro x
  obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective (K.toCycles 0 1) (e.hom x)
  exact ⟨z, (ConcreteCategory.bijective_of_isIso e.hom).1
    ((ConcreteCategory.congr_hom he z).trans hz)⟩

private theorem iCycles_inj : Function.Injective ((homogeneousCochains X).iCycles 1) := by
  let K := homogeneousCochains X
  let h₁ := K.cyclesIsKernel 1 2 (by simp)
  let h₂ := TopModuleCat.isLimitKer (K.d 1 2)
  let e := IsLimit.conePointUniqueUpToIso h₁ h₂
  have he : e.hom ≫ TopModuleCat.kerι (K.d 1 2) = K.iCycles 1 :=
    IsLimit.conePointUniqueUpToIso_hom_comp h₁ h₂ WalkingParallelPair.zero
  intro x y hxy
  apply (ConcreteCategory.bijective_of_isIso e.hom).1
  apply Subtype.ext
  exact (ConcreteCategory.congr_hom he x).trans (hxy.trans (ConcreteCategory.congr_hom he y).symm)

private theorem d_one (F : (homogeneousCochains X).X 1) (x y z : G) :
    (((homogeneousCochains X).d 1 2).hom F).1 x y z = F.1 y z - (F.1 x z - F.1 x y) := by
  rw [homogeneousCochains.d_apply]
  rfl

private theorem boundary_of_cycle (K : CochainComplex (TopModuleCat k) ℕ) (i : ℕ)
    (z : K.cycles i) : K.d i (i + 1) (K.iCycles i z) = 0 :=
  ConcreteCategory.congr_hom (K.iCycles_d i (i + 1)) z

private theorem homogeneous_value (z : cocycles X 1) (x y : G) :
    ((homogeneousCochains X).iCycles 1 z).1 x y =
      representative X z y - representative X z x := by
  have h0 := boundary_of_cycle (homogeneousCochains X) 1 z
  have heval := d_one X ((homogeneousCochains X).iCycles 1 z) 1 x y
  have hzero : (((homogeneousCochains X).d 1 2).hom
      ((homogeneousCochains X).iCycles 1 z)).1 1 x y = 0 :=
    congrArg (fun c ↦ c.1 1 x y) h0
  rw [hzero] at heval
  change _ = ((homogeneousCochains X).iCycles 1 z).1 1 y -
    ((homogeneousCochains X).iCycles 1 z).1 1 x
  exact sub_eq_zero.mp heval.symm

theorem representative_mul (z : cocycles X 1) (g h : G) :
    representative X z (g * h) = representative X z g + X.ρ g (representative X z h) := by
  let F := (homogeneousCochains X).iCycles 1 z
  have he : X.ρ g (F.1 (g⁻¹ * g) (g⁻¹ * (g * h))) = F.1 g (g * h) :=
    DFunLike.congr_fun (DFunLike.congr_fun (F.2 g) g) (g * h)
  rw [inv_mul_cancel, inv_mul_cancel_left] at he
  change X.ρ g (representative X z h) = _ at he
  exact (eq_add_of_sub_eq' ((homogeneous_value X z g (g * h)).symm.trans he.symm))

private theorem killed_of_principal (z : cocycles X 1) (n : ℕ) (a : X)
    (hz : ∀ g, n • representative X z g = X.ρ g a - a) : n • π X 1 z = 0 := by
  let K := homogeneousCochains X
  let f : C(G, X) := n • representative X z + ContinuousMap.const G a
  have hf (g : G) : f g = X.ρ g a := by
    change n • representative X z g + a = _
    rw [hz, sub_add_cancel]
  have hmem : f ∈ ((TopRep.resolution' X).X 0).ρ.invariants := by
    intro g
    ext x
    change X.ρ g (f (g⁻¹ * x)) = f x
    rw [hf, hf, ← show X.ρ (g * (g⁻¹ * x)) a = X.ρ g (X.ρ (g⁻¹ * x) a) by
      rw [map_mul]; rfl, mul_inv_cancel_left]
  let b : K.X 0 := ⟨f, hmem⟩
  have hb : K.toCycles 0 1 b = n • z := by
    apply iCycles_inj X
    rw [show K.iCycles 1 (K.toCycles 0 1 b) = K.d 0 1 b from
      ConcreteCategory.congr_hom (K.toCycles_i 0 1) b, map_nsmul]
    apply Subtype.ext
    ext x y
    have hd : (K.d 0 1 b).1 x y = f y - f x := by rw [homogeneousCochains.d_apply]; rfl
    change (K.d 0 1 b).1 x y = n • (K.iCycles 1 z).1 x y
    rw [hd, homogeneous_value X z x y, nsmul_sub]
    change (n • representative X z y + a) - (n • representative X z x + a) = _
    abel
  rw [← map_nsmul, ← hb]
  exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ 0 1) b

/-- The size of a representative's image annihilates its cohomology class. -/
theorem card_range_annihilates (z : cocycles X 1) (h : (Set.range (representative X z)).Finite) :
    Nat.card (Set.range (representative X z)) • π X 1 z = 0 := by
  obtain ⟨a, ha⟩ := principal_of_finite_range
    (fun g ↦ (X.ρ g).toLinearMap.toAddMonoidHom) _ (representative_mul X z) h
  exact killed_of_principal X z _ a ha

/-- First continuous cohomology of a compact group with discrete coefficients is torsion. -/
theorem continuousH1_torsion [CompactSpace G] [DiscreteTopology X]
    (x : continuousCohomology 1 X) : ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  obtain ⟨z, rfl⟩ := rep_surjective X x
  have h := (isCompact_range (representative X z).continuous).finite_of_discrete
  have : Finite (Set.range (representative X z)) := h
  exact ⟨_, Nat.card_pos, card_range_annihilates X z h⟩

end Cohomology

/-- Every element of the registered Tate–Shafarevich group is torsion over
every number field, in any universe. -/
theorem sha_torsion {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve.Affine K)
    (x : E.tateShafarevich) : ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  have : CompactSpace (Field.absoluteGaloisGroup K) := by
    change CompactSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    infer_instance
  have : DiscreteTopology (WeierstrassCurve.Affine.galoisRepresentation E).V :=
    ⟨(WeierstrassCurve.Affine.galoisRepresentation E).hV3.ext_iff.mpr fun _ ↦ Iff.rfl⟩
  obtain ⟨n, hn, h⟩ := continuousH1_torsion E.galoisRepresentation x.val
  exact ⟨n, hn, Subtype.ext h⟩

theorem sha_isTorsion {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) :
    IsAddTorsion E.tateShafarevich :=
  fun x ↦ isOfFinAddOrder_iff_nsmul_eq_zero.mpr (sha_torsion E x)

end BSDCompactH1Torsion

/- Recovering the exact order of a torsion group from sparse finite descent data.
The finite descent layers are the subgroups killed by n factorial. -/

namespace BSDFactorialLayers

open Filter Set
open scoped Topology

variable (A : Type*) [AddCommGroup A]

def layer (n : ℕ) : AddSubgroup A := (nsmulAddMonoidHom (α := A) n.factorial).ker

theorem monotone_layer : Monotone (layer A) := by
  intro m n h x hx
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial h
  change n.factorial • x = 0
  rw [hd, mul_comm, mul_smul, (show m.factorial • x = 0 from hx), smul_zero]

theorem exists_mem_layer (ht : ∀ x : A, ∃ d : ℕ, 0 < d ∧ d • x = 0) (x : A) :
    ∃ n : ℕ, x ∈ layer A n := by
  obtain ⟨d, hd, hdx⟩ := ht x
  obtain ⟨e, he⟩ := Nat.dvd_factorial hd (le_refl d)
  refine ⟨d, ?_⟩
  change d.factorial • x = 0
  rw [he, mul_comm, mul_smul, hdx, smul_zero]

/-- Arbitrarily distant nonempty finite layers under a common bound force
one of the layers to be the entire group, even when no finiteness of any
individual layer was known beforehand. -/
theorem exists_top_of_cofinal_small (ht : ∀ x : A, ∃ d : ℕ, 0 < d ∧ d • x = 0)
    {B : ℕ} (hB : ∀ k : ℕ, ∃ n ≥ k, 0 < Nat.card (layer A n) ∧ Nat.card (layer A n) ≤ B) :
    ∃ N : ℕ, layer A N = ⊤ ∧ Finite A := by
  have finite_layer (n : ℕ) : Finite (layer A n) := by
    obtain ⟨m, hm, hp, _⟩ := hB n
    have := Nat.finite_of_card_ne_zero hp.ne'
    exact Finite.of_injective _ (AddSubgroup.inclusion_injective (monotone_layer A hm))
  let c (n : ℕ) := Nat.card (layer A n)
  have hmono : Monotone c := fun m n h ↦ Nat.card_le_card_of_injective _
    (AddSubgroup.inclusion_injective (monotone_layer A h))
  have hbound : BddAbove (range c) := by
    refine ⟨B, ?_⟩
    rintro x ⟨n, rfl⟩
    obtain ⟨m, hm, _, hmb⟩ := hB n
    exact (hmono hm).trans hmb
  obtain ⟨N, hN⟩ := Nat.sSup_mem (range_nonempty c) hbound
  have htop : layer A N = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨m, hm⟩ := exists_mem_layer A ht x
    have heq : layer A N = layer A (max m N) :=
      AddSubgroup.eq_of_le_of_card_ge (monotone_layer A (le_max_right m N))
        (show c (max m N) ≤ c N by rw [hN]; exact le_csSup hbound (mem_range_self _))
    rw [heq]
    exact monotone_layer A (le_max_left m N) hm
  refine ⟨N, htop, ?_⟩
  have h : Finite (⊤ : AddSubgroup A) := htop ▸ finite_layer N
  exact Finite.of_equiv _ (AddSubgroup.topEquiv : (⊤ : AddSubgroup A) ≃+ A).toEquiv

/-- A positive finite limit of even a cofinal subsequence of the layer
orders identifies the full group's cardinal exactly. -/
theorem finite_and_card_of_subsequence
    (ht : ∀ x : A, ∃ d : ℕ, 0 < d ∧ d • x = 0)
    (u : ℕ → ℕ) (hu : Tendsto u atTop atTop) {C : ℝ} (hC : 0 < C)
    (hlim : Tendsto (fun i ↦ (Nat.card (layer A (u i)) : ℝ)) atTop (𝓝 C)) :
    Finite A ∧ (Nat.card A : ℝ) = C := by
  obtain ⟨B, hB⟩ := exists_nat_gt (C + 1)
  have hgood : ∀ᶠ i in atTop, 0 < (Nat.card (layer A (u i)) : ℝ) ∧
      (Nat.card (layer A (u i)) : ℝ) < B :=
    (hlim.eventually (lt_mem_nhds hC)).and
      (hlim.eventually (gt_mem_nhds (show C < (B : ℝ) by linarith)))
  have hcof (k : ℕ) : ∃ n ≥ k, 0 < Nat.card (layer A n) ∧ Nat.card (layer A n) ≤ B := by
    obtain ⟨i, hi, hlo, hhi⟩ := ((tendsto_atTop.1 hu k).and hgood).exists
    refine ⟨u i, hi, ?_, ?_⟩
    · exact_mod_cast hlo
    · exact_mod_cast hhi.le
  obtain ⟨N, hN, hfin⟩ := exists_top_of_cofinal_small A ht hcof
  refine ⟨hfin, tendsto_nhds_unique ?_ hlim⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_atTop.1 hu N] with i hi
  have he : layer A (u i) = ⊤ := top_unique (hN ▸ monotone_layer A hi)
  rw [he, Nat.card_congr (AddSubgroup.topEquiv : (⊤ : AddSubgroup A) ≃+ A).toEquiv]

end BSDFactorialLayers

namespace BSDGlobalDescent

open Filter
open scoped Topology

/-- A single subsequence of factorial-descent counts with a positive finite real limit
already proves finiteness of the actual Sha group and recovers its exact order.
No separate assumptions on finite-level cohomology or the ellipticity of E are needed. -/
theorem finite_sha_of_layer_limit {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve.Affine K) (u : ℕ → ℕ) (hu : Tendsto u atTop atTop)
    {C : ℝ} (hC : 0 < C)
    (hl : Tendsto (fun i ↦ (Nat.card (BSDFactorialLayers.layer E.tateShafarevich (u i)) : ℝ))
      atTop (𝓝 C)) : Finite E.tateShafarevich ∧ (Nat.card E.tateShafarevich : ℝ) = C := by
  exact BSDFactorialLayers.finite_and_card_of_subsequence _ (BSDCompactH1Torsion.sha_torsion E)
    u hu hC hl

end BSDGlobalDescent
