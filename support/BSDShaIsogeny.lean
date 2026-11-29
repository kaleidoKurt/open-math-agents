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
