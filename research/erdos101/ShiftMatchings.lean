import Mathlib

/-! Two translates of a set of roots in affine general position produce edge-disjoint
induced matchings. The two vertex classes are separate copies, even when the output sets
overlap in the ambient real vector space. -/
namespace ShiftMatchings
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- There are at most two distinct roots on every spanned line. -/
def NoThree (Q : Set V) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ∀ z ∈ Q, z ∈ line[ℝ,x,y] → z=x ∨ z=y

private theorem scalar_injective (a : ℝ) (ha : a≠0) :
    Function.Injective (fun x : V => a • x) := (LinearEquiv.smulOfNeZero ℝ V a ha).injective

/-- The vector between a right and a left vertex recovers the shift. -/
theorem shift_from_pair (a b : ℝ) (hab : a ≠ b) (x s : V) :
    (b-a)⁻¹ • ((x+b • s)-(x+a • s)) = s := by
  have h : (x+b • s)-(x+a • s) = (b-a) • s := by module
  rw [h,smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr hab.symm),one_smul]

/-- The root of a putative cross-edge is the indicated affine division on the line of roots. -/
theorem cross_root (a b : ℝ) (hab : a≠b) (x y z s t : V)
    (hl : x+a • s = z+a • t) (hr : y+b • s = z+b • t) :
    z = AffineMap.lineMap x y (-a/(b-a)) := by
  have h : (b-a) • (z-x) = (-a) • (y-x) := by
    linear_combination (norm := module) (-b) • hl + a • hr
  apply scalar_injective (b-a) (sub_ne_zero.mpr hab.symm)
  change (b-a) • z = (b-a) • AffineMap.lineMap x y (-a/(b-a))
  rw [AffineMap.lineMap_apply_module',smul_add,smul_smul]
  have hc : (b-a)*(-a/(b-a)) = -a := by field_simp [sub_ne_zero.mpr hab.symm]
  rw [hc,←h]
  module

/-- With no restriction on the second shift, the affine-division obstruction is exact.
Thus a single specified division, rather than every collinear triple, controls cross-edges. -/
theorem cross_root_iff (a b : ℝ) (hab : a≠b) (x y z s : V) :
    (∃ t : V, x+a • s = z+a • t ∧ y+b • s = z+b • t) ↔
      z = AffineMap.lineMap x y (-a/(b-a)) := by
  constructor
  · rintro ⟨t,hl,hr⟩
    exact cross_root a b hab x y z s t hl hr
  · rintro rfl
    refine ⟨s+(b-a)⁻¹ • (y-x),?_⟩
    have hc : b*(b-a)⁻¹ = 1 + a*(b-a)⁻¹ := by field_simp [sub_ne_zero.mpr hab.symm]; ring
    rw [AffineMap.lineMap_apply_module']
    simp only [div_eq_mul_inv,neg_mul,neg_smul,smul_add,smul_smul,hc,add_smul,one_smul]
    constructor <;> abel

/-- Two eligible pairs at opposite ends of a single shift cannot use two distinct roots when
their mixed edge also comes from the construction. The shifts coincide as well. -/
theorem no_cross (Q : Set V) (hQ : NoThree Q) (a b : ℝ) (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≠ b) {x y z s t : V} (hx : x ∈ Q) (hy : y ∈ Q) (hz : z ∈ Q)
    (hl : x+a • s = z+a • t) (hr : y+b • s = z+b • t) : x=y ∧ s=t := by
  have only (he : x=y) : x=y ∧ s=t := by
    subst y
    have hd : (x+b • s)-(x+a • s) = (z+b • t)-(z+a • t) := by rw [hl,hr]
    exact ⟨rfl,by simpa only [shift_from_pair a b hab] using congrArg (fun p : V => (b-a)⁻¹ • p) hd⟩
  by_cases he : x=y
  · exact only he
  have hc : z ∈ line[ℝ,x,y] := mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    ⟨_,(cross_root a b hab x y z s t hl hr).symm⟩
  rcases hQ x hx y hy he z hz hc with rfl | rfl
  · have hs : s=t := scalar_injective a ha (add_left_cancel hl)
    exact ⟨(add_right_cancel (hs ▸ hr)).symm,hs⟩
  · have hs : s=t := scalar_injective b hb (add_left_cancel hr)
    exact ⟨add_right_cancel (hs ▸ hl),hs⟩

def eligible (Q Y Z : Finset V) (a b : ℝ) (s : V) :=
  Q.filter fun x => x+a • s ∈ Y ∧ x+b • s ∈ Z

def block (Q Y Z : Finset V) (a b : ℝ) (s : V) :=
  (eligible Q Y Z a b s).image fun x => (x+a • s,x+b • s)

theorem mem_block {Q Y Z : Finset V} {a b : ℝ} {s y z : V} :
    (y,z) ∈ block Q Y Z a b s ↔
      ∃ x ∈ eligible Q Y Z a b s, x+a • s = y ∧ x+b • s = z := by
  simp [block,Prod.ext_iff]

theorem block_card (Q Y Z : Finset V) (a b : ℝ) (s : V) :
    (block Q Y Z a b s).card = (eligible Q Y Z a b s).card := by
  apply card_image_of_injective
  intro x y he
  exact add_right_cancel (congrArg Prod.fst he)

theorem block_disjoint (Q Y Z : Finset V) (a b : ℝ) (hab : a ≠ b) {s t : V} (hst : s≠t) :
    Disjoint (block Q Y Z a b s) (block Q Y Z a b t) := by
  apply disjoint_left.mpr
  rintro ⟨y,z⟩ hs ht
  obtain ⟨x,_,hly,hrz⟩ := mem_block.mp hs
  obtain ⟨x',_,hly',hrz'⟩ := mem_block.mp ht
  have h₁ := shift_from_pair a b hab x s
  have h₂ := shift_from_pair a b hab x' t
  rw [hly,hrz] at h₁
  rw [hly',hrz'] at h₂
  exact hst (h₁.symm.trans h₂)

def edges (Q Y Z S : Finset V) (a b : ℝ) := S.biUnion (block Q Y Z a b)

theorem edges_card (Q Y Z S : Finset V) (a b : ℝ) (hab : a ≠ b) :
    (edges Q Y Z S a b).card = ∑ s ∈ S, (eligible Q Y Z a b s).card := by
  rw [edges,card_biUnion (fun _ _ _ _ hst => block_disjoint Q Y Z a b hab hst)]
  simp only [block_card]

private theorem block_left {Q Y Z : Finset V} {a b : ℝ} {s y z z' : V}
    (h : (y,z) ∈ block Q Y Z a b s) (h' : (y,z') ∈ block Q Y Z a b s) : z=z' := by
  obtain ⟨x,_,hl,hr⟩ := mem_block.mp h
  obtain ⟨x',_,hl',hr'⟩ := mem_block.mp h'
  obtain rfl : x=x' := add_right_cancel (hl.trans hl'.symm)
  exact hr.symm.trans hr'

private theorem block_right {Q Y Z : Finset V} {a b : ℝ} {s y y' z : V}
    (h : (y,z) ∈ block Q Y Z a b s) (h' : (y',z) ∈ block Q Y Z a b s) : y=y' := by
  obtain ⟨x,_,hl,hr⟩ := mem_block.mp h
  obtain ⟨x',_,hl',hr'⟩ := mem_block.mp h'
  obtain rfl : x=x' := add_right_cancel (hr.trans hr'.symm)
  exact hl.symm.trans hl'

/-- An edge in the union connecting two vertices covered by a block belongs to that block. -/
theorem closed_rectangle (Q Y Z S : Finset V) (hQ : NoThree (Q : Set V)) (a b : ℝ)
    (ha : a≠0) (hb : b≠0) (hab : a≠b) {s y z y' z' : V}
    (hl : (y,z') ∈ block Q Y Z a b s) (hr : (y',z) ∈ block Q Y Z a b s)
    (he : (y,z) ∈ edges Q Y Z S a b) : (y,z) ∈ block Q Y Z a b s := by
  obtain ⟨x,hx,hxy,hxz'⟩ := mem_block.mp hl
  obtain ⟨x',hx',_,hx'z⟩ := mem_block.mp hr
  obtain ⟨t,_,ht⟩ := mem_biUnion.mp he
  obtain ⟨u,hu,huy,huz⟩ := mem_block.mp ht
  obtain ⟨hxx',_⟩ := no_cross _ hQ a b ha hb hab (mem_filter.mp hx).1
    (mem_filter.mp hx').1 (mem_filter.mp hu).1 (hxy.trans huy.symm) (hx'z.trans huz.symm)
  exact mem_block.mpr ⟨x,hx,hxy,hxx' ▸ hx'z⟩

private def sideRel (Y Z : Finset V) (E : Finset (V × V)) : (Y ⊕ Z) → (Y ⊕ Z) → Prop
  | .inl y, .inr z => ((y : V),(z : V)) ∈ E
  | .inr z, .inl y => ((y : V),(z : V)) ∈ E
  | _, _ => False

/-- The graph lives on exactly |Y|+|Z| vertices, counting separate copies of common values. -/
def graph (Y Z : Finset V) (E : Finset (V × V)) : SimpleGraph (Y ⊕ Z) where
  Adj := sideRel Y Z E
  symm := ⟨by rintro (x|x) (y|y) <;> exact id⟩
  loopless := ⟨by rintro (x|x) <;> exact id⟩

omit [AddCommGroup V] [Module ℝ V] in
theorem vertex_count (Y Z : Finset V) : Fintype.card (Y ⊕ Z) = Y.card+Z.card := by simp

/-- The subgraph has exactly the endpoints of edges of its shift, with no isolated vertices. -/
def matching (Q Y Z S : Finset V) (a b : ℝ) (s : V) (hs : s ∈ S) :
    (graph Y Z (edges Q Y Z S a b)).Subgraph where
  verts v := ∃ w, sideRel Y Z (block Q Y Z a b s) v w
  Adj := sideRel Y Z (block Q Y Z a b s)
  adj_sub := by
    rintro (v|v) (w|w) h
    · exact h.elim
    · exact mem_biUnion.mpr ⟨s,hs,h⟩
    · exact mem_biUnion.mpr ⟨s,hs,h⟩
    · exact h.elim
  edge_vert {v w} h := ⟨w,h⟩
  symm := (graph Y Z (block Q Y Z a b s)).symm

theorem is_matching (Q Y Z S : Finset V) (a b : ℝ) (s : V) (hs : s∈S) :
    (matching Q Y Z S a b s hs).IsMatching := by
  rintro (y|z) ⟨w,hw⟩
  · rcases w with w|w
    · exact hw.elim
    · refine ⟨.inr w,hw,?_⟩
      rintro (v|v) hv
      · exact hv.elim
      · exact congrArg Sum.inr (Subtype.ext (block_left hv hw))
  · rcases w with w|w
    · refine ⟨.inl w,hw,?_⟩
      rintro (v|v) hv
      · exact congrArg Sum.inl (Subtype.ext (block_right hv hw))
      · exact hv.elim
    · exact hw.elim

theorem is_induced (Q Y Z S : Finset V) (hQ : NoThree (Q : Set V)) (a b : ℝ)
    (ha : a≠0) (hb : b≠0) (hab : a≠b) (s : V) (hs : s∈S) :
    (matching Q Y Z S a b s hs).IsInduced := by
  let M := matching Q Y Z S a b s hs
  let G := graph Y Z (edges Q Y Z S a b)
  have cross (y : Y) (z : Z) : Sum.inl y ∈ M.verts → Sum.inr z ∈ M.verts →
      G.Adj (.inl y) (.inr z) → M.Adj (.inl y) (.inr z) := by
    rintro ⟨w,hw⟩ ⟨v,hv⟩ he
    rcases w with w|w
    · exact hw.elim
    rcases v with v|v
    · exact closed_rectangle Q Y Z S hQ a b ha hb hab hw hv he
    · exact hv.elim
  rintro (v|v) hv (w|w) hw he
  · exact he.elim
  · exact cross v w hv hw he
  · exact cross w v hw hv he
  · exact he.elim

private theorem outputs {Q Y Z : Finset V} {a b : ℝ} {s y z : V}
    (he : (y,z) ∈ block Q Y Z a b s) : y ∈ Y ∧ z ∈ Z := by
  obtain ⟨x,hx,rfl,rfl⟩ := mem_block.mp he
  exact (mem_filter.mp hx).2

/-- Cardinality in the actual SimpleGraph subgraph, as unordered undirected edges. -/
theorem matching_card (Q Y Z S : Finset V) (a b : ℝ) (s : V) (hs : s∈S) :
    (matching Q Y Z S a b s hs).edgeSet.ncard = (eligible Q Y Z a b s).card := by
  let B := block Q Y Z a b s
  let f (p : B) : Sym2 (Y ⊕ Z) :=
    s(Sum.inl ⟨p.1.1,(outputs p.2).1⟩,Sum.inr ⟨p.1.2,(outputs p.2).2⟩)
  have hinj : Function.Injective f := by
    intro p q he
    rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,_⟩
    · exact Subtype.ext (Prod.ext (congrArg Subtype.val (Sum.inl.inj h₁))
        (congrArg Subtype.val (Sum.inr.inj h₂)))
    · contradiction
  have hrange : Set.range f = (matching Q Y Z S a b s hs).edgeSet := by
    ext e
    constructor
    · rintro ⟨p,rfl⟩
      exact p.2
    · induction e using Sym2.inductionOn with | _ v w =>
      intro he
      rcases v with v|v <;> rcases w with w|w
      · exact he.elim
      · exact ⟨⟨((v : V),(w : V)),he⟩,rfl⟩
      · exact ⟨⟨((w : V),(v : V)),he⟩,Sym2.eq_swap⟩
      · exact he.elim
  rw [←hrange,Set.ncard_range_of_injective hinj]
  simpa [B] using block_card Q Y Z a b s

theorem graph_partition (Q Y Z S : Finset V) (a b : ℝ) :
    (graph Y Z (edges Q Y Z S a b)).edgeSet =
      ⋃ s : S, (matching Q Y Z S a b s s.2).edgeSet := by
  have h (p : V × V) : p ∈ edges Q Y Z S a b ↔ ∃ s : S, p ∈ block Q Y Z a b s := by
    simp [edges]
  ext e
  induction e using Sym2.inductionOn with | _ v w =>
    rw [Set.mem_iUnion]
    rcases v with v|v <;> rcases w with w|w
    · exact iff_of_false id (fun ⟨_,he⟩ => he.elim)
    · exact h _
    · exact h _
    · exact iff_of_false id (fun ⟨_,he⟩ => he.elim)

theorem graph_pairwise_disjoint (Q Y Z S : Finset V) (a b : ℝ) (hab : a≠b) :
    Pairwise (fun s t : S => Disjoint (matching Q Y Z S a b s s.2).edgeSet
      (matching Q Y Z S a b t t.2).edgeSet) := by
  intro s t hst
  have hne : (s : V) ≠ (t : V) := fun h => hst (Subtype.ext h)
  have hd := disjoint_left.mp (block_disjoint Q Y Z a b hab hne)
  apply Set.disjoint_left.mpr
  intro e
  induction e using Sym2.inductionOn with | _ v w =>
    rcases v with v|v <;> rcases w with w|w
    · exact fun he => he.elim
    · exact fun he hf => hd he hf
    · exact fun he hf => hd he hf
    · exact fun he => he.elim

/-- Each eligible shift produces an induced matching of its full size. The matchings
partition the edges of one graph on exactly the two output sets. -/
theorem rs_realization (Q Y Z S : Finset V) (hQ : NoThree (Q : Set V))
    (a b : ℝ) (ha : a≠0) (hb : b≠0) (hab : a≠b) :
    ∃ (G : SimpleGraph (Y ⊕ Z)) (M : S → G.Subgraph),
      Fintype.card (Y ⊕ Z)=Y.card+Z.card ∧ G.edgeSet = ⋃ s, (M s).edgeSet ∧
      Pairwise (fun s t => Disjoint (M s).edgeSet (M t).edgeSet) ∧
      ∀ s, (M s).IsInduced ∧ (M s).IsMatching ∧ (M s).edgeSet.ncard=(eligible Q Y Z a b s).card := by
  refine ⟨graph Y Z (edges Q Y Z S a b),fun s => matching Q Y Z S a b s s.2,vertex_count _ _,
    graph_partition _ _ _ _ _ _,graph_pairwise_disjoint _ _ _ _ _ _ hab,?_⟩
  intro s
  exact ⟨is_induced _ _ _ _ hQ _ _ ha hb hab _ _,is_matching _ _ _ _ _ _ _ _,matching_card _ _ _ _ _ _ _ _⟩

/-- info: 'ShiftMatchings.cross_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cross_root

/-- info: 'ShiftMatchings.cross_root_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cross_root_iff

/-- info: 'ShiftMatchings.rs_realization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rs_realization

end
end ShiftMatchings
