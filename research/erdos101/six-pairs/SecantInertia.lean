import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.Perm.Sign

/-! The group-theoretic and finite Galois consequences of a transposition
in a normal fixing subgroup. The geometric source of inertia is a separate
input in the secant argument. -/
namespace SecantInertia

open Equiv Equiv.Perm

variable {α : Type*} [Finite α] [DecidableEq α]

/-- Conjugates of one transposition generate the full finite symmetric group. -/
theorem normal_eq_top_of_isSwap (H : Subgroup (Perm α)) (hN : H.Normal)
    {σ : Perm α} (hs : σ.IsSwap) (hσ : σ ∈ H) : H = ⊤ := by
  apply top_unique
  rw [← closure_isSwap, Subgroup.closure_le]
  obtain ⟨a,b,hab,rfl⟩ := hs
  rintro τ ⟨x,y,hxy,rfl⟩
  obtain ⟨g,hg⟩ := isConj_iff.mp (isConj_swap hab hxy)
  exact hg ▸ hN.conj_mem _ hσ g

/-- A homomorphism killing a transposition is the trivial homomorphism. -/
theorem hom_eq_one_of_isSwap {G : Type*} [Group G] (f : Perm α →* G)
    {σ : Perm α} (hs : σ.IsSwap) (hk : f σ = 1) : f = 1 :=
  MonoidHom.ker_eq_top_iff.mp (normal_eq_top_of_isSwap f.ker inferInstance hs hk)

/-- In a finite Galois extension with the full symmetric group, a normal
intermediate fixing subgroup containing a transposition fixes just the base field. -/
theorem intermediateField_eq_bot_of_isSwap {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (e : (L ≃ₐ[K] L) ≃* Perm α)
    (M : IntermediateField K L) (hN : M.fixingSubgroup.Normal)
    {σ : L ≃ₐ[K] L} (hs : (e σ).IsSwap) (hσ : σ ∈ M.fixingSubgroup) :
    M = ⊥ := by
  have hmap := normal_eq_top_of_isSwap (M.fixingSubgroup.map e)
    (MulEquiv.normal_map_iff.mpr hN) hs ⟨σ,hσ,rfl⟩
  have htop : M.fixingSubgroup = ⊤ := by
    apply Subgroup.map_injective (f := (e : (L ≃ₐ[K] L) →* Perm α)) e.injective
    rw [hmap,Subgroup.map_top_of_surjective _ e.surjective]
  rw [← IsGalois.fixedField_fixingSubgroup M, htop, IsGalois.fixedField_top]

end SecantInertia
