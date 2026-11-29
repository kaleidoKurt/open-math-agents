import FormalConjecturesForMathlib.AlgebraicGeometry.EllipticCurve.TateShafarevich
import Mathlib

/-! Finite nonzero stabilization of the 2-power torsion layers under a pair of
additive homomorphisms whose two composites are multiplication by their degree.
The elementary group argument applies to the cardinal predicate in weakBSD.R1.H2. -/

namespace BSDShaIsogeny

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def layer (A : Type*) [AddCommGroup A] (n : ℕ) : AddSubgroup A :=
  (nsmulAddMonoidHom (α := A) (2 ^ n)).ker

def StabilizesAt (A : Type*) [AddCommGroup A] (N : ℕ) : Prop :=
  ∀ n ≥ N, Nat.card (layer A n) ≠ 0 ∧
    Nat.card (layer A (n + 1)) = Nat.card (layer A n)

def BoundedAt (A : Type*) [AddCommGroup A] (N : ℕ) : Prop :=
  ∀ n, layer A n ≤ layer A N

private lemma layer_mono : Monotone (layer A) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  change 2 ^ n • x = 0 at hx
  change 2 ^ (n + 1) • x = 0
  rw [pow_succ', mul_smul, hx, smul_zero]

private lemma finite_layer (h : Finite (layer A 1)) (n : ℕ) : Finite (layer A n) := by
  induction n with
  | zero =>
    exact Finite.of_injective _ (AddSubgroup.inclusion_injective
      (layer_mono (A := A) (by decide : 0 ≤ 1)))
  | succ n ih =>
    let f : layer A (n + 1) →+ A :=
      (nsmulAddMonoidHom (α := A) 2).comp (layer A (n + 1)).subtype
    apply f.finite_iff_finite_ker_range.mpr
    constructor
    · let embed (x : f.ker) : layer A 1 := ⟨x.val.val, by
          change 2 ^ 1 • x.val.val = 0
          simpa only [pow_one] using (show 2 • x.val.val = 0 from x.property)⟩
      exact Finite.of_injective embed (fun _ _ hxy ↦
        Subtype.ext (Subtype.ext (congrArg (fun z : layer A 1 ↦ z.val) hxy)))
    · let embed (y : f.range) : layer A n := ⟨y.val, by
          obtain ⟨x, hx⟩ := y.property
          change 2 ^ n • y.val = 0
          rw [← hx]
          change 2 ^ n • 2 • x.val = 0
          rw [← mul_smul, ← pow_succ]
          exact x.property⟩
      exact Finite.of_injective embed (fun _ _ hxy ↦
        Subtype.ext (congrArg (fun z : layer A n ↦ z.val) hxy))

private lemma bounded_of_stabilizes {N : ℕ} (h : StabilizesAt A N) : BoundedAt A N := by
  have step (n : ℕ) (hn : N ≤ n) : layer A (n + 1) ≤ layer A n := by
    let inc := AddSubgroup.inclusion (layer_mono (A := A) (Nat.le_succ n))
    have := Nat.finite_of_card_ne_zero (h (n + 1) (by omega)).1
    have sur := ((Nat.bijective_iff_injective_and_card inc).mpr
      ⟨AddSubgroup.inclusion_injective _, (h n hn).2.symm⟩).surjective
    intro x hx
    obtain ⟨y, hy⟩ := sur ⟨x, hx⟩
    have hyx : y.val = x := congrArg (fun z : layer A (n + 1) ↦ z.val) hy
    rw [← hyx]
    exact y.property
  intro n
  rcases le_total n N with hle | hle
  · exact layer_mono hle
  · induction n, hle using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (step n hn).trans ih

private lemma stabilizes_of_bounded {N : ℕ} (hfin : Finite (layer A 1))
    (h : BoundedAt A N) : StabilizesAt A N := by
  intro n hn
  have := finite_layer hfin n
  refine ⟨Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩, ?_⟩
  have heq : layer A (n + 1) = layer A n :=
    le_antisymm ((h _).trans (layer_mono hn)) (layer_mono (Nat.le_succ _))
  rw [heq]

/-- A single composite suffices to transfer a bound on all 2-primary orders. -/
theorem boundedAt_transfer (f : A →+ B) (g : B →+ A) {d N : ℕ}
    (hd : d ≠ 0) (hfg : ∀ y, f (g y) = d • y) (h : BoundedAt A N) :
    BoundedAt B (N + d.factorization 2) := by
  intro n y hy
  change 2 ^ n • y = 0 at hy
  have hgy : g y ∈ layer A n := by
    change 2 ^ n • g y = 0
    rw [← map_nsmul, hy, map_zero]
  have hgN : 2 ^ N • g y = 0 := h n hgy
  have hmul : (2 ^ N * d) • y = 0 := by
    rw [mul_smul, ← hfg, ← map_nsmul, hgN, map_zero]
  let u := d / 2 ^ d.factorization 2
  have hc : (2 ^ n).Coprime u := (Nat.coprime_ordCompl Nat.prime_two hd).pow_left n
  have ho := hc.coprime_dvd_left (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hy)
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mp (ho.dvd_of_dvd_mul_right ?_)
  rw [pow_add, mul_assoc, Nat.ordProj_mul_ordCompl_eq_self]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr hmul

/-- The onset shifts by at most the exponent of 2 in the degree. -/
theorem stabilizesAt_transfer (f : A →+ B) (g : B →+ A) {d N : ℕ}
    (hd : d ≠ 0) (hfg : ∀ y, f (g y) = d • y) (hfin : Finite (layer B 1))
    (h : StabilizesAt A N) : StabilizesAt B (N + d.factorization 2) :=
  stabilizes_of_bounded hfin (boundedAt_transfer f g hd hfg (bounded_of_stabilizes h))

theorem stabilizes_iff (f : A →+ B) (g : B →+ A) {d : ℕ} (hd : d ≠ 0)
    (hgf : ∀ x, g (f x) = d • x) (hfg : ∀ y, f (g y) = d • y)
    (hA : Finite (layer A 1)) (hB : Finite (layer B 1)) :
    (∃ N, StabilizesAt A N) ↔ ∃ N, StabilizesAt B N :=
  ⟨fun ⟨_, h⟩ ↦ ⟨_, stabilizesAt_transfer f g hd hfg hB h⟩,
   fun ⟨_, h⟩ ↦ ⟨_, stabilizesAt_transfer g f hd hgf hA h⟩⟩

private def layerMap (f : A →+ B) (n : ℕ) : layer A n →+ layer B n :=
  (f.comp (layer A n).subtype).codRestrict _ fun x ↦ by
    change 2 ^ n • f x.val = 0
    rw [← map_nsmul, (show 2 ^ n • x.val = 0 from x.property), map_zero]

private lemma undo {a b : ℤ} {d n : ℕ}
    (hab : a * (d : ℤ) + b * ((2 ^ n : ℕ) : ℤ) = 1) (x : layer A n) :
    a • (d • x.val) = x.val := by
  calc
    a • (d • x.val) = (a * (d : ℤ)) • x.val := by rw [mul_smul, natCast_zsmul]
    _ = (a * (d : ℤ) + b * ((2 ^ n : ℕ) : ℤ)) • x.val := by
      rw [add_smul, mul_smul b, natCast_zsmul, (show 2 ^ n • x.val = 0 from x.property),
        smul_zero, add_zero]
    _ = x.val := by rw [hab, one_smul]

/-- At odd degree the given map induces an additive equivalence on each layer,
including infinite layers. -/
noncomputable def oddLayerEquiv (f : A →+ B) (g : B →+ A) {d : ℕ} (hd : Odd d)
    (hgf : ∀ x, g (f x) = d • x) (hfg : ∀ y, f (g y) = d • y) (n : ℕ) :
    layer A n ≃+ layer B n := by
  apply AddEquiv.ofBijective (layerMap f n)
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr (hd.coprime_two_right.pow_right n)
  constructor
  · intro x y hxy
    have he := congrArg (fun z : layer B n ↦ a • (g z.val)) hxy
    change a • g (f x.val) = a • g (f y.val) at he
    rw [hgf, hgf, undo hab x, undo hab y] at he
    exact Subtype.ext he
  · intro y
    refine ⟨a • layerMap g n y, Subtype.ext ?_⟩
    change f (a • g y.val) = y.val
    rw [map_zsmul, hfg, undo hab y]

theorem card_layer_odd (f : A →+ B) (g : B →+ A) {d : ℕ} (hd : Odd d)
    (hgf : ∀ x, g (f x) = d • x) (hfg : ∀ y, f (g y) = d • y) (n : ℕ) :
    Nat.card (layer A n) = Nat.card (layer B n) :=
  Nat.card_congr (oddLayerEquiv f g hd hgf hfg n).toEquiv

end BSDShaIsogeny


/-! Naturality of the two local restriction kernels defining the Tate–Shafarevich group
in this pin. A morphism of geometric Galois representations induces an additive
map on the actual Sha groups. -/

namespace BSDShaFunctor
open CategoryTheory ContinuousCohomology

universe u v
variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

private noncomputable abbrev coeff {A B : TopRep.{u} ℤ G} (f : A ⟶ B) (n : ℕ) :
    continuousCohomology n A ⟶ continuousCohomology n B :=
  ContinuousCohomology.map (X := A) (Y := B) (ContinuousMonoidHom.id G) f n

private noncomputable abbrev restrictMap (φ : H →ₜ* G) (A : TopRep.{u} ℤ G) (n : ℕ) :
    continuousCohomology n A ⟶ continuousCohomology n (TopRep.res (φ : H →* G) A) :=
  ContinuousCohomology.map (X := A) (Y := TopRep.res (φ : H →* G) A) φ (𝟙 _) n

private theorem restriction_square (φ : H →ₜ* G) {A B : TopRep.{u} ℤ G} (f : A ⟶ B) (n : ℕ) :
    coeff f n ≫ restrictMap φ B n =
    restrictMap φ A n ≫ coeff (A := TopRep.res (φ : H →* G) A) (B := TopRep.res (φ : H →* G) B)
      ((TopRep.resFunctor (φ : H →* G)).map f) n := by
  have left := ContinuousCohomology.map_comp (X := A) (Y := B) (Z := TopRep.res (φ : H →* G) B)
    (ContinuousMonoidHom.id G) φ f (𝟙 _) n
  have right := ContinuousCohomology.map_comp (X := A) (Y := TopRep.res (φ : H →* G) A)
    (Z := TopRep.res (φ : H →* G) B) φ (ContinuousMonoidHom.id H) (𝟙 _) ((TopRep.resFunctor _).map f) n
  refine left.symm.trans (Eq.trans ?_ right)
  apply congrArg (fun w : TopRep.res (φ : H →* G) A ⟶ TopRep.res (φ : H →* G) B =>
    ContinuousCohomology.map (X := A) (Y := TopRep.res (φ : H →* G) B) φ w n)
  ext
  rfl

private theorem preserves_local {K : Type u} {V : Type v} [Field K] (F : V → Type u)
    [∀ v, Field (F v)] [∀ v, Algebra K (F v)]
    {A B : TopRep.{u} ℤ (Field.absoluteGaloisGroup K)} (f : A ⟶ B) (n : ℕ)
    {x : continuousCohomology n A} (hx : x ∈ ContinuousCohomology.tateShafarevich F A n) :
    (coeff f n).hom x ∈
      ContinuousCohomology.tateShafarevich F B n := by
  apply (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mpr
  intro v
  let φ := Field.absoluteGaloisGroup.map (algebraMap K (F v))
  have zero := (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mp hx v
  have comm := congrArg (fun k => TopModuleCat.Hom.hom k x) (restriction_square φ f n)
  change (restrictMap φ B n).hom ((coeff f n).hom x) = 0
  change (restrictMap φ A n).hom x = 0 at zero
  simpa only [TopModuleCat.hom_comp,ContinuousLinearMap.comp_apply,zero,map_zero] using comm

private theorem resolution_add {A B : TopRep.{u} ℤ G} (f g : A ⟶ B) (j : ℕ) :
    resolutionMap (X := A) (Y := B) (ContinuousMonoidHom.id G) (f+g) j =
      resolutionMap (X := A) (Y := B) (ContinuousMonoidHom.id G) f j +
      resolutionMap (X := A) (Y := B) (ContinuousMonoidHom.id G) g j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (TopRep.coind₁Functor ℤ G).map (resolutionMap (X := A) (Y := B) (ContinuousMonoidHom.id G) (f+g) j) =
      (TopRep.coind₁Functor ℤ G).map (resolutionMap (X := A) (Y := B) (ContinuousMonoidHom.id G) f j) +
      (TopRep.coind₁Functor ℤ G).map (resolutionMap (X := A) (Y := B) (ContinuousMonoidHom.id G) g j)
    rw [ih,Functor.map_add]

private theorem cochains_add {A B : TopRep.{u} ℤ G} (f g : A ⟶ B) :
    cochainsMap (X := A) (Y := B) (ContinuousMonoidHom.id G) (f+g) =
      cochainsMap (X := A) (Y := B) (ContinuousMonoidHom.id G) f +
      cochainsMap (X := A) (Y := B) (ContinuousMonoidHom.id G) g := by
  ext j : 1
  change (TopRep.invariantsFunctor ℤ G).map (resolutionMap (X := A) (Y := B) (ContinuousMonoidHom.id G) (f+g) (j+1)) =
    (TopRep.invariantsFunctor ℤ G).map (resolutionMap (X := A) (Y := B) (ContinuousMonoidHom.id G) f (j+1)) +
    (TopRep.invariantsFunctor ℤ G).map (resolutionMap (X := A) (Y := B) (ContinuousMonoidHom.id G) g (j+1))
  rw [resolution_add,Functor.map_add]

private theorem coeff_add {A B : TopRep.{u} ℤ G} (f g : A ⟶ B) (n : ℕ) :
    coeff (f+g) n = coeff f n + coeff g n := by
  unfold coeff ContinuousCohomology.map
  rw [cochains_add,HomologicalComplex.homologyMap_add]

open WeierstrassCurve NumberField IsDedekindDomain
variable {K : Type*} [Field K] [NumberField K] {E F J : WeierstrassCurve.Affine K}

/-- A Galois-equivariant coefficient morphism preserves both the finite and infinite
place conditions on the global cohomology class. -/
noncomputable def shaMap (f : E.galoisRepresentation ⟶ F.galoisRepresentation) :
    E.tateShafarevich →+ F.tateShafarevich where
  toFun x := ⟨(coeff f 1).hom x.val,
    ⟨preserves_local (K := K) (A := E.galoisRepresentation) (B := F.galoisRepresentation)
          (fun v : InfinitePlace K => v.Completion) f 1 (x := x.val) x.2.1,
       preserves_local (K := K) (A := E.galoisRepresentation) (B := F.galoisRepresentation)
          (fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K) f 1 (x := x.val) x.2.2⟩⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.val y.val)

theorem shaMap_id (x : E.tateShafarevich) :
    shaMap (𝟙 E.galoisRepresentation) x = x := by
  apply Subtype.ext
  exact congrArg (fun k : continuousCohomology 1 E.galoisRepresentation ⟶
      continuousCohomology 1 E.galoisRepresentation => k.hom x.val)
    (ContinuousCohomology.map_id E.galoisRepresentation 1)

theorem shaMap_comp (f : E.galoisRepresentation ⟶ F.galoisRepresentation)
    (g : F.galoisRepresentation ⟶ J.galoisRepresentation) (x : E.tateShafarevich) :
    shaMap (CategoryStruct.comp f g) x = shaMap g (shaMap f x) := by
  apply Subtype.ext
  have h := ContinuousCohomology.map_comp (X := E.galoisRepresentation)
    (Y := F.galoisRepresentation) (Z := J.galoisRepresentation)
    (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)) (ContinuousMonoidHom.id _) f g 1
  exact congrArg (fun k => TopModuleCat.Hom.hom k x.val) h

theorem shaMap_add (f g : E.galoisRepresentation ⟶ F.galoisRepresentation)
    (x : E.tateShafarevich) : shaMap (f+g) x = shaMap f x + shaMap g x := by
  apply Subtype.ext
  exact congrArg (fun k : continuousCohomology 1 E.galoisRepresentation ⟶
      continuousCohomology 1 F.galoisRepresentation => k.hom x.val) (coeff_add f g 1)

theorem shaMap_degree (d : ℕ) (x : E.tateShafarevich) :
    shaMap (d • 𝟙 E.galoisRepresentation) x = d • x := by
  induction d with
  | zero =>
    simp only [zero_smul]
    have h := shaMap_add (E := E) (F := E) 0 0 x
    rw [add_zero] at h
    exact add_left_cancel (show shaMap (0 : E.galoisRepresentation ⟶ E.galoisRepresentation) x + 
        shaMap (0 : E.galoisRepresentation ⟶ E.galoisRepresentation) x =
        shaMap (0 : E.galoisRepresentation ⟶ E.galoisRepresentation) x + 0 by simpa using h.symm)
  | succ d ih => rw [succ_nsmul,shaMap_add,ih,shaMap_id,succ_nsmul]

/-- A dual pair on geometric coefficients already gives a dual pair on the
locally trivial cohomology classes, including the scalar degree identities. -/
theorem shaMap_dual (f : E.galoisRepresentation ⟶ F.galoisRepresentation)
    (g : F.galoisRepresentation ⟶ E.galoisRepresentation) (d : ℕ)
    (fg : f ≫ g = d • 𝟙 E.galoisRepresentation)
    (gf : g ≫ f = d • 𝟙 F.galoisRepresentation) :
    (∀ x, shaMap g (shaMap f x) = d • x) ∧ (∀ y, shaMap f (shaMap g y) = d • y) := by
  exact ⟨fun x => by rw [← shaMap_comp,fg,shaMap_degree],
    fun y => by rw [← shaMap_comp,gf,shaMap_degree]⟩

end BSDShaFunctor


namespace BSDShaTransport
open CategoryTheory BSDShaFunctor BSDShaIsogeny

variable {K : Type*} [Field K] [NumberField K] {E F : WeierstrassCurve.Affine K}

/-- The exact nonzero cardinal plateaus of the BSD reduction transfer between
the two curve groups under a pair of dual geometric Galois-module maps. -/
theorem onset (f : E.galoisRepresentation ⟶ F.galoisRepresentation)
    (g : F.galoisRepresentation ⟶ E.galoisRepresentation) {d N : ℕ} (hd : d ≠ 0)
    (fg : CategoryStruct.comp f g = d • 𝟙 E.galoisRepresentation)
    (gf : CategoryStruct.comp g f = d • 𝟙 F.galoisRepresentation)
    (hfin : Finite {y : F.tateShafarevich // (2 : ℕ) • y = 0})
    (h : StabilizesAt E.tateShafarevich N) :
    StabilizesAt F.tateShafarevich (N + d.factorization 2) :=
  stabilizesAt_transfer (shaMap f) (shaMap g) hd (shaMap_dual f g d fg gf).2 hfin h

/-- An odd-degree pair gives equal cardinalities at every individual level. -/
theorem odd_card (f : E.galoisRepresentation ⟶ F.galoisRepresentation)
    (g : F.galoisRepresentation ⟶ E.galoisRepresentation) {d : ℕ} (hd : Odd d)
    (fg : CategoryStruct.comp f g = d • 𝟙 E.galoisRepresentation)
    (gf : CategoryStruct.comp g f = d • 𝟙 F.galoisRepresentation) (n : ℕ) :
    Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0} =
    Nat.card {x : F.tateShafarevich // (2^n : ℕ) • x = 0} :=
  card_layer_odd (shaMap f) (shaMap g) hd (shaMap_dual f g d fg gf).1
    (shaMap_dual f g d fg gf).2 n

end BSDShaTransport
