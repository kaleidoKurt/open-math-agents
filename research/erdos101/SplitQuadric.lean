import Mathlib

/-! Proper chords of the Segre quadric and matrix intertwiners in dimension two. -/

namespace SplitQuadric

open Matrix Module
open scoped Matrix Classical
noncomputable section

abbrev Vector₂ := Fin 2 → ℝ
abbrev Matrix₂ := Matrix (Fin 2) (Fin 2) ℝ

/-- The vector perpendicular to b in the chosen ruling coordinates. -/
def J (b : Vector₂) : Vector₂ := ![-b 1,b 0]

/-- The oriented area of two ruling vectors. -/
def wedge (b b' : Vector₂) : ℝ := b 0*b' 1 - b 1*b' 0

/-- The coefficient of the output ruling vector is the oriented determinant. -/
theorem chord_identity (a b a' b' : Vector₂) (s t : ℝ) :
    (s • vecMulVec a b + t • vecMulVec a' b') *ᵥ J b = (t*wedge b b') • a' := by
  funext i
  simp [mulVec,dotProduct,Fin.sum_univ_two,J,wedge,vecMulVec_apply]
  ring

/-- The determinant factors into the two ruling determinants and both chord coefficients. -/
theorem chord_det (a b a' b' : Vector₂) (s t : ℝ) :
    (s • vecMulVec a b + t • vecMulVec a' b').det = s*t*wedge a a'*wedge b b' := by
  simp [Matrix.det_fin_two,wedge,vecMulVec_apply]
  ring

/-- An invertible point on the chord sends J b to a nonzero vector in the ruling
of a'. The hypothesis b ≠ 0 follows already from invertibility. -/
theorem proper_chord (p : Matrix₂) (a b a' b' : Vector₂) (s t : ℝ)
    (hp : p = s • vecMulVec a b + t • vecMulVec a' b') (hd : p.det ≠ 0) :
    p *ᵥ J b ≠ 0 ∧ p *ᵥ J b ∈ Submodule.span ℝ ({a'} : Set Vector₂) := by
  have hb : b ≠ 0 := by
    rintro rfl
    exact hd (by rw [hp,chord_det]; simp [wedge])
  have hJ : J b ≠ 0 := by
    intro h
    apply hb
    funext i
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    fin_cases i <;> simp_all [J]
  refine ⟨fun h => hJ ((Matrix.mulVec_injective_of_det_ne_zero hd) (h.trans (mulVec_zero p).symm)), ?_⟩
  rw [hp,chord_identity]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- Linear maps intertwining the fixed operators A and B. Choosing B=A gives
the centralizer and B=−A the anticommutant. -/
def intertwiners (A B : Matrix₂) : Submodule ℝ Matrix₂ where
  carrier := {X | X*A = B*X}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hX hY
    change X*A = B*X at hX
    change Y*A = B*Y at hY
    change (X+Y)*A = B*(X+Y)
    rw [add_mul,mul_add,hX,hY]
  smul_mem' := by
    intro c X hX
    change X*A = B*X at hX
    change (c • X)*A = B*(c • X)
    simp [hX]

/-- A nonscalar 2 by 2 matrix has a cyclic vector. The image of that vector
determines every intertwiner from the matrix to any target B. -/
theorem finrank_intertwiners (A B : Matrix₂) (hA : ∀ c : ℝ, A ≠ c • 1) :
    Module.finrank ℝ (intertwiners A B) ≤ 2 := by
  classical
  obtain ⟨z,hz⟩ : ∃ z : Vector₂, LinearIndependent ℝ ![z, A *ᵥ z] := by
    by_contra! h
    obtain ⟨c,hc⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
      (f := Matrix.toLin' A) h
    apply hA c
    apply Matrix.toLin'.injective
    simpa [Matrix.toLin'_one, Module.End.one_eq_id] using hc
  let basis := basisOfLinearIndependentOfCardEqFinrank hz (by simp)
  have hbas : ⇑basis = ![z,A *ᵥ z] := coe_basisOfLinearIndependentOfCardEqFinrank ..
  let ev : intertwiners A B →ₗ[ℝ] Vector₂ :=
    { toFun := fun X => X.val *ᵥ z
      map_add' := fun X Y => Matrix.add_mulVec X.val Y.val z
      map_smul' := fun c X => Matrix.smul_mulVec c X.val z }
  have inj : Function.Injective ev := by
    intro X Y heq
    change X.val *ᵥ z = Y.val *ᵥ z at heq
    apply Subtype.ext
    apply Matrix.toLin'.injective
    apply basis.ext
    intro i
    rw [hbas]
    have hX : X.val * A = B * X.val := X.property
    have hY : Y.val * A = B * Y.val := Y.property
    fin_cases i
    · exact heq
    · change X.val *ᵥ (A *ᵥ z) = Y.val *ᵥ (A *ᵥ z)
      rw [mulVec_mulVec,mulVec_mulVec,hX,hY,← mulVec_mulVec,← mulVec_mulVec,heq]
  simpa using LinearMap.finrank_le_finrank_of_injective inj

/-- The centralizer and anticommutant bounds hold also for singular nonscalar matrices. -/
theorem centralizer_and_anticommutant (A : Matrix₂) (hA : ∀ c : ℝ, A ≠ c • 1) :
    Module.finrank ℝ (intertwiners A A) ≤ 2 ∧
    Module.finrank ℝ (intertwiners A (-A)) ≤ 2 :=
  ⟨finrank_intertwiners A A hA,finrank_intertwiners A (-A) hA⟩

/-- In dimension two the scalar ambiguity of projective commutation is a
sign, so all invertible projectively commuting matrices lie in two linear spaces. -/
theorem projective_commutant {A X : Matrix₂} (hA : A.det ≠ 0) (hX : X.det ≠ 0)
    (h : ∃ μ : ℝ, X*A = μ • (A*X)) :
    X ∈ intertwiners A A ∨ X ∈ intertwiners A (-A) := by
  obtain ⟨μ,hμ⟩ := h
  have hdet : X.det*A.det = μ^2*(A.det*X.det) := by
    simpa [Matrix.det_smul,Matrix.det_mul] using congrArg Matrix.det hμ
  have heq : (μ^2-1)*(A.det*X.det) = 0 := by linear_combination -hdet
  have hsq : μ^2 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right (mul_ne_zero hA hX))
  obtain rfl | rfl := sq_eq_one_iff.mp hsq
  · left
    change X*A = A*X
    simpa using hμ
  · right
    change X*A = (-A)*X
    simpa using hμ

/-- A left translate of a projective commutant meets a family with at most
four representatives on every projective line in at most eight representatives. -/
theorem translated_commutant_card (P : Finset Matrix₂) (g A : Matrix₂)
    (hd : A.det ≠ 0) (hn : ∀ c : ℝ, A ≠ c • 1)
    (hcap : ∀ U : Submodule ℝ Matrix₂, Module.finrank ℝ U ≤ 2 →
      (P.filter (·∈U)).card ≤ 4)
    (hcoset : ∀ X ∈ P, ∃ Y : Matrix₂, Y.det ≠ 0 ∧
      (∃ μ : ℝ, Y*A = μ • (A*Y)) ∧ X = g*Y) : P.card ≤ 8 := by
  classical
  let f : Matrix₂ →ₗ[ℝ] Matrix₂ := LinearMap.mulLeft ℝ g
  let U := (intertwiners A A).map f
  let V := (intertwiners A (-A)).map f
  have hU : Module.finrank ℝ U ≤ 2 :=
    (Submodule.finrank_map_le ..).trans (finrank_intertwiners A A hn)
  have hV : Module.finrank ℝ V ≤ 2 :=
    (Submodule.finrank_map_le ..).trans (finrank_intertwiners A (-A) hn)
  have hcover : P ⊆ P.filter (·∈U) ∪ P.filter (·∈V) := by
    intro X hX
    obtain ⟨Y,hdY,hY,rfl⟩ := hcoset X hX
    obtain h | h := projective_commutant hd hdY hY
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hX, Y,h,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hX, Y,h,rfl⟩)
  exact ((Finset.card_le_card hcover).trans (Finset.card_union_le ..)).trans
    (Nat.add_le_add (hcap U hU) (hcap V hV))

/-- info: 'SplitQuadric.proper_chord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms proper_chord

/-- info: 'SplitQuadric.centralizer_and_anticommutant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms centralizer_and_anticommutant

/-- info: 'SplitQuadric.projective_commutant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms projective_commutant

/-- info: 'SplitQuadric.translated_commutant_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms translated_commutant_card

end
end SplitQuadric
