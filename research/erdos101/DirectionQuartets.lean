import MergedBoundedRatios

/-! An obstruction to realizing primitive additive directions on projective lines.
The homogeneous restricted-sum estimate is from the merged R2.H2 proof of
@yves-pires, with upstream credits to @ubuwaits and Adam McKenna.
The preserved linear projection here specifies observed vector coordinates.
No generic choice of projection is required. -/

namespace DirectionQuartets
open EuclideanGeometry Finset Erdos101.ProjectiveSums
open scoped Classical
noncomputable section

/-- A vector in the span of two lifts is determined by its projected coordinates
when the two projected vectors are linearly independent. -/
theorem forced_lift {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (π : V →ₗ[ℝ] W) {x y z : V}
    (hxy : LinearIndependent ℝ ![π x,π y]) (hz : z ∈ Submodule.span ℝ {x,y})
    (a b : ℝ) (hproj : π z = a • π x + b • π y) : z = a • x + b • y := by
  obtain ⟨c,d,hcd⟩ := Submodule.mem_span_pair.mp hz
  have he : c • π x + d • π y = a • π x + b • π y := by
    simpa only [map_add,map_smul] using (congrArg π hcd).trans hproj
  have hcoef : (![c,d] : Fin 2 → ℝ) = ![a,b] := by
    apply hxy.fintypeLinearCombination_injective
    simpa [Fintype.linearCombination_apply,Fin.sum_univ_two] using he
  have hca : c = a := congrFun hcoef 0
  have hdb : d = b := congrFun hcoef 1
  simpa only [hca,hdb] using hcd.symm

/-- The arithmetic progression of homogeneous vectors forced by a collinear
quartet of projected directions u, v, u+v, u+2v. -/
theorem quartet_midpoint {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (π : V →ₗ[ℝ] W) {x y z w : V}
    (hxy : LinearIndependent ℝ ![π x,π y])
    (hz : z ∈ Submodule.span ℝ {x,y}) (hw : w ∈ Submodule.span ℝ {x,y})
    (hpz : π z = π x + π y) (hpw : π w = π x + (2 : ℝ) • π y) :
    z = x+y ∧ w = x+(2 : ℝ) • y ∧ (1/2 : ℝ) • x + (1/2 : ℝ) • w = z := by
  have hz' : z = x+y := by
    simpa using forced_lift π hxy hz 1 1 (by simpa using hpz)
  have hw' : w = x+(2 : ℝ) • y := by
    simpa using forced_lift π hxy hw 1 2 (by simpa using hpw)
  refine ⟨hz',hw',?_⟩
  rw [hz',hw']
  module

/-- In coordinates (u,F(u)), projective collinearity forces the two scalar
identities directly. The projected vectors can be arbitrary independent reals. -/
theorem graph_values (F : ℝ² → ℝ) {u v : ℝ²} (huv : LinearIndependent ℝ ![u,v])
    (h₁ : (u+v,F (u+v)) ∈ Submodule.span ℝ {(u,F u),(v,F v)})
    (h₂ : (u+(2 : ℝ) • v,F (u+(2 : ℝ) • v)) ∈ Submodule.span ℝ {(u,F u),(v,F v)}) :
    F (u+v) = F u + F v ∧ F (u+(2 : ℝ) • v) = F u + 2*F v := by
  have h := quartet_midpoint (LinearMap.fst ℝ ℝ² ℝ)
    (x := (u,F u)) (y := (v,F v)) (z := (u+v,F (u+v)))
    (w := (u+(2 : ℝ) • v,F (u+(2 : ℝ) • v))) huv h₁ h₂ rfl rfl
  exact ⟨congrArg Prod.snd h.1,congrArg Prod.snd h.2.1⟩

/-- In any affine chart, projective collinearity of the labels implies linear
incidence of their homogeneous representatives, with arbitrary nonzero gauges. -/
theorem lift_mem_span {x y z : ℝ²} (f g h : Height) (hz : z ∈ line[ℝ,x,y]) :
    lift h z ∈ Submodule.span ℝ {lift f x,lift g y} := by
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  rw [AffineMap.lineMap_apply_module] at ht
  let a := (h z : ℝ)*(1-t)/(f x : ℝ)
  let b := (h z : ℝ)*t/(g y : ℝ)
  have ha : a*(f x : ℝ) = (h z : ℝ)*(1-t) := by simp [a]
  have hb : b*(g y : ℝ) = (h z : ℝ)*t := by simp [b]
  apply Submodule.mem_span_pair.mpr
  refine ⟨a,b,Prod.ext ?_ ?_⟩
  · change a*(f x : ℝ)+b*(g y : ℝ) = (h z : ℝ)
    rw [ha,hb]
    ring
  · change a • ((f x : ℝ) • x) + b • ((g y : ℝ) • y) = (h z : ℝ) • z
    rw [smul_smul,smul_smul,ha,hb,←ht,smul_add,smul_smul,smul_smul]

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- Even without a fourth witness, only o(n²) ordered pairs can admit a collinear
third label whose prescribed direction is their vector sum. -/
theorem sparse_sum_direction_pairs (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ (π : (ℝ × ℝ²) →ₗ[ℝ] W) (f g h : Height),
    (((S ×ˢ S).filter (fun p => LinearIndependent ℝ ![π (lift f p.1),π (lift g p.2)] ∧
        ∃ z ∈ S, z ∈ line[ℝ,p.1,p.2] ∧ π (lift h z) = π (lift f p.1) + π (lift g p.2))).card : ℝ)
      < ε*(S.card : ℝ)^2 := by
  obtain ⟨N,hN⟩ := sparse_homogeneous_sums ε hε
  refine ⟨N,?_⟩
  intro S hn hcap π f g h
  apply lt_of_le_of_lt _ (hN S hn hcap f g h)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨hpS,hxy,z,hz,hl,hd⟩ := mem_filter.mp hp
  have he := forced_lift π hxy (lift_mem_span f g h hl) 1 1 (by simpa using hd)
  exact mem_filter.mpr ⟨hpS,mem_image.mpr ⟨z,hz,by simpa using he⟩⟩

/-- Ordered quadruples of planar labels in four roles, with a possibly different
nonzero gauge in each role. Only the projected directions are prescribed. -/
def quartets (S : Finset ℝ²) (π : (ℝ × ℝ²) →ₗ[ℝ] W) (f g h k : Height) :
    Finset (ℝ² × ℝ² × ℝ² × ℝ²) :=
  (S ×ˢ S ×ˢ S ×ˢ S).filter fun ⟨x,y,z,w⟩ =>
    LinearIndependent ℝ ![π (lift f x),π (lift g y)] ∧
    z ∈ line[ℝ,x,y] ∧ w ∈ line[ℝ,x,y] ∧
    π (lift h z) = π (lift f x) + π (lift g y) ∧
    π (lift k w) = π (lift f x) + (2 : ℝ) • π (lift g y)

/-- Counts the ordered quartets themselves. Given the first pair of labels,
the two remaining homogeneous vectors and therefore their labels are determined. -/
theorem sparse_quartets (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ (π : (ℝ × ℝ²) →ₗ[ℝ] W) (f g h k : Height),
      ((quartets S π f g h k).card : ℝ) < ε*(S.card : ℝ)^2 := by
  obtain ⟨N,hN⟩ := sparse_homogeneous_sums ε hε
  refine ⟨N,?_⟩
  intro S hn hcap π f g h k
  let A := quartets S π f g h k
  have spec {x y z w} (ha : (x,y,z,w) ∈ A) :
      lift h z = lift f x + lift g y ∧ lift k w = lift f x + (2 : ℝ) • lift g y := by
    obtain ⟨_,hxy,hz,hw,hp,hr⟩ := mem_filter.mp ha
    have hid := quartet_midpoint π hxy (lift_mem_span f g h hz) (lift_mem_span f g k hw) hp hr
    exact ⟨hid.1,hid.2.1⟩
  apply lt_of_le_of_lt _ (hN S hn hcap f g h)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun v : ℝ² × ℝ² × ℝ² × ℝ² => (v.1,v.2.1))
  · rintro ⟨x,y,z,w⟩ ha
    obtain ⟨hxyz,_⟩ := mem_filter.mp ha
    obtain ⟨hx,hy,hz,_⟩ := by simpa only [mem_product] using hxyz
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,mem_image.mpr ⟨z,hz,(spec ha).1⟩⟩
  · rintro ⟨x,y,z,w⟩ ha ⟨x',y',z',w'⟩ ha' he
    obtain rfl : x = x' := congrArg Prod.fst he
    obtain rfl : y = y' := congrArg Prod.snd he
    obtain ⟨hz,hw⟩ := spec ha
    obtain ⟨hz',hw'⟩ := spec ha'
    obtain rfl : z = z' := lift_injective h (hz.trans hz'.symm)
    obtain rfl : w = w' := lift_injective k (hw.trans hw'.symm)
    rfl

/-- info: 'DirectionQuartets.sparse_quartets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sparse_quartets

/-- info: 'DirectionQuartets.sparse_sum_direction_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sparse_sum_direction_pairs

/-- info: 'DirectionQuartets.graph_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms graph_values

end
end DirectionQuartets
