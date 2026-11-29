import Mathlib

/-! Displacements and commuting products of two reflections of a real bilinear form. -/

namespace ReflectionPlane

open LinearMap Submodule
open LinearMap (BilinForm)
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The normalized covector sending a nonisotropic normal to two. -/
def coefficient (B : BilinForm ℝ V) (u : V) : V →ₗ[ℝ] ℝ :=
  (2 / B u u) • B u

/-- Reflection in the hyperplane perpendicular to a nonisotropic normal. -/
def reflection (B : BilinForm ℝ V) (u : V) : V →ₗ[ℝ] V :=
  Module.preReflection u (coefficient B u)

theorem reflection_apply (B : BilinForm ℝ V) (u x : V) :
    reflection B u x = x - (2 * B u x / B u u) • u := by
  rw [reflection, Module.preReflection_apply]
  congr 2
  simp [coefficient, div_mul_eq_mul_div]

private theorem coeff_self (B : BilinForm ℝ V) {u : V} (hu : B u u ≠ 0) :
    coefficient B u u = 2 := by
  simp [coefficient, hu]

private theorem reflect_self (B : BilinForm ℝ V) {u : V} (hu : B u u ≠ 0) :
    reflection B u u = -u :=
  Module.preReflection_apply_self (coeff_self B hu)

private theorem involutive (B : BilinForm ℝ V) {u : V} (hu : B u u ≠ 0) :
    Function.Involutive (reflection B u) :=
  Module.involutive_preReflection (coeff_self B hu)

private theorem exists_separator (B : BilinForm ℝ V) (hB : B.Nondegenerate)
    {u v : V} (hv : B v v ≠ 0) (hi : LinearIndependent ℝ ![u,v]) :
    ∃ x, B v x = 0 ∧ B u x ≠ 0 := by
  classical
  by_contra! h
  let a := B u v / B v v
  have hz : u - a • v = 0 := by
    apply hB.1
    intro z
    let t := B v z / B v v
    have hzero : B v (z - t • v) = 0 := by
      simp [t, hv]
    have h' := h (z - t • v) hzero
    simp only [map_sub, map_smul, smul_eq_mul] at h'
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    dsimp [a,t] at *
    linear_combination (norm := ring_nf) h'
  exact (linearIndependent_fin2.mp hi).2 a (sub_eq_zero.mp hz).symm

private theorem displacement (B : BilinForm ℝ V) (u v x : V) :
    ((reflection B u ∘ₗ reflection B v) - (LinearMap.id : Module.End ℝ V)) x =
      -(coefficient B v x) • v - (coefficient B u (reflection B v x)) • u := by
  change reflection B u (reflection B v x) - x = _
  rw [show reflection B u (reflection B v x) =
    reflection B v x - coefficient B u (reflection B v x) • u from Module.preReflection_apply ..]
  nth_rw 1 [show reflection B v x = x - coefficient B v x • v from Module.preReflection_apply ..]
  rw [neg_smul]
  abel

/-- The displacement has exactly the plane of the two normals as its image.
There is no dimension restriction and the form restricted to that plane may be degenerate. -/
theorem range_product_sub_id (B : BilinForm ℝ V) (hB : B.Nondegenerate)
    {u v : V} (hu : B u u ≠ 0) (hv : B v v ≠ 0) (hi : LinearIndependent ℝ ![u,v]) :
    LinearMap.range ((reflection B u ∘ₗ reflection B v) - LinearMap.id) =
      Submodule.span ℝ ({u,v} : Set V) := by
  let P := Submodule.span ℝ ({u,v} : Set V)
  have huP : u ∈ P := Submodule.subset_span (by simp)
  have hvP : v ∈ P := Submodule.subset_span (by simp)
  let F := (reflection B u ∘ₗ reflection B v) - LinearMap.id
  change LinearMap.range F = P
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    rw [show F x = _ from displacement B u v x]
    exact P.sub_mem (P.smul_mem _ hvP) (P.smul_mem _ huP)
  · obtain ⟨x,hvx,hux⟩ := exists_separator B hB hv hi
    have hvx' : coefficient B v x = 0 := by simp [coefficient,hvx]
    have hux' : coefficient B u x ≠ 0 := by simp [coefficient,hu,hux]
    have hfix : reflection B v x = x := by simp [reflection,Module.preReflection_apply,hvx']
    have hur : u ∈ LinearMap.range F := by
      apply ((LinearMap.range F).smul_mem_iff (neg_ne_zero.mpr hux')).mp
      refine ⟨x,?_⟩
      simpa [F,hvx',hfix] using displacement B u v x
    have hvr : v ∈ LinearMap.range F := by
      apply ((LinearMap.range F).smul_mem_iff (show -(2:ℝ) ≠ 0 by norm_num)).mp
      have him : F v ∈ LinearMap.range F := ⟨v,rfl⟩
      rw [show F v = _ from displacement B u v v, coeff_self B hv] at him
      exact ((LinearMap.range F).sub_mem_iff_left
        ((LinearMap.range F).smul_mem _ hur)).mp him
    apply Submodule.span_le.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with he | he
    · exact he ▸ hur
    · exact (Set.mem_singleton_iff.mp he) ▸ hvr

private theorem reflect_mem (B : BilinForm ℝ V) {u x : V} {P : Submodule ℝ V}
    (hu : u ∈ P) (hx : x ∈ P) : reflection B u x ∈ P :=
  (Module.preReflection_apply u (coefficient B u) x).symm ▸
    P.sub_mem hx (P.smul_mem _ hu)

private theorem neg_eigenspace (B : BilinForm ℝ V) {v y : V}
    (hy : reflection B v y = -y) : y ∈ Submodule.span ℝ ({v} : Set V) := by
  let L := Submodule.span ℝ ({v} : Set V)
  have hvL : v ∈ L := Submodule.subset_span (by simp)
  apply (L.smul_mem_iff (show (2:ℝ) ≠ 0 by norm_num)).mp
  have h : y - coefficient B v y • v = -y := hy
  have heq : (2:ℝ) • y = coefficient B v y • v := by
    calc
      (2:ℝ) • y = y - (-y) := by rw [two_smul]; abel
      _ = y - (y - coefficient B v y • v) := by rw [h]
      _ = coefficient B v y • v := by abel
  rw [heq]
  exact L.smul_mem _ hvL

/-- If two reflection products with the same first normal commute, and the
first pair of normals is independent and nonorthogonal, the third normal lies
in their plane. -/
theorem normal_mem_of_commute (B : BilinForm ℝ V) (hB : B.Nondegenerate)
    {u v w : V} (hu : B u u ≠ 0) (hv : B v v ≠ 0) (hi : LinearIndependent ℝ ![u,v])
    (huv : B u v ≠ 0)
    (hcomm : Commute (reflection B u ∘ₗ reflection B w) (reflection B u ∘ₗ reflection B v)) :
    w ∈ Submodule.span ℝ ({u,v} : Set V) := by
  let P := Submodule.span ℝ ({u,v} : Set V)
  let A := reflection B u ∘ₗ reflection B v
  let C := reflection B u ∘ₗ reflection B w
  have hrange : LinearMap.range (A - LinearMap.id) = P := range_product_sub_id B hB hu hv hi
  have hpoint (x : V) : C (A x) = A (C x) :=
    congrArg (fun f : Module.End ℝ V => f x) hcomm.eq
  have hpres (x : V) (hx : x ∈ P) : C x ∈ P := by
    rw [← hrange] at hx ⊢
    obtain ⟨z,hz⟩ := hx
    refine ⟨C z,?_⟩
    calc
      A (C z) - C z = C (A z - z) := by rw [map_sub,hpoint]
      _ = C x := congrArg C hz
  have huP : u ∈ P := Submodule.subset_span (by simp)
  have hvP : v ∈ P := Submodule.subset_span (by simp)
  by_contra hw
  have hfix (x : V) (hx : x ∈ P) : reflection B w x = x := by
    have hRw : reflection B w x ∈ P := by
      have hh := reflect_mem B huP (hpres x hx)
      change reflection B u (reflection B u (reflection B w x)) ∈ P at hh
      rwa [involutive B hu] at hh
    have hc : coefficient B w x = 0 := by
      by_contra hc
      apply hw
      apply (P.smul_mem_iff hc).mp
      have hh := P.sub_mem hx hRw
      simpa [reflection,Module.preReflection_apply] using hh
    simp [reflection,Module.preReflection_apply,hc]
  have hvAP : A v ∈ P := reflect_mem B huP (reflect_mem B hvP hvP)
  have hrest := hpoint v
  change reflection B u (reflection B w (A v)) =
    reflection B u (reflection B v (reflection B u (reflection B w v))) at hrest
  rw [hfix _ hvAP, hfix _ hvP] at hrest
  have hvneg := (involutive B hu).injective hrest
  change reflection B u (reflection B v v) = reflection B v (reflection B u v) at hvneg
  rw [reflect_self B hv,map_neg] at hvneg
  let L := Submodule.span ℝ ({v} : Set V)
  have hRuL : reflection B u v ∈ L := neg_eigenspace B hvneg.symm
  have hvL : v ∈ L := Submodule.subset_span (by simp)
  have hcoeff : coefficient B u v ≠ 0 := by simp [coefficient,hu,huv]
  have huL : u ∈ L := by
    apply (L.smul_mem_iff hcoeff).mp
    simpa [reflection,Module.preReflection_apply] using L.sub_mem hvL hRuL
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp huL
  exact (linearIndependent_fin2.mp hi).2 c hc

/-- info: 'ReflectionPlane.range_product_sub_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms range_product_sub_id

/-- info: 'ReflectionPlane.normal_mem_of_commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms normal_mem_of_commute

end
end ReflectionPlane
