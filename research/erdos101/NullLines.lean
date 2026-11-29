import Mathlib

/-! Sparse generator lines of a projective quadric containing no projective plane.

The finite packing step follows @Masselorc's registered triangle-removal proof
in Erdos101.erdos_101.R3.H2.R3. Here only the incidences of four-element blocks
enter, so the estimate is uniform across dimensions and quadratic forms. -/

namespace NullLines
open Finset Submodule SimpleGraph
open scoped Classical
noncomputable section

/-- A pair lies in some common block. -/
def joined {α ι : Type*} (S : ι → Finset α) (x y : α) := ∃ i, x ∈ S i ∧ y ∈ S i

/-- The single threshold is independent of the line family and ambient dimension. -/
def threshold (ε : ℝ) := ⌈4 / triangleRemovalBound ε⌉₊ + 1

/-- A linear four-uniform family without a triangle spanning multiple blocks has
uniformly subquadratic size. Blocks are labeled, and distinct blocks share at most one vertex. -/
theorem sparse_blocks {α ι : Type*} [Fintype α] [Fintype ι] (S : ι → Finset α)
    (hfour : ∀ i, (S i).card = 4)
    (hlin : ∀ i j x y, x∈S i → y∈S i → x∈S j → y∈S j → x ≠ y → i=j)
    (hclose : ∀ i x y z, x∈S i → y∈S i → x ≠ y → joined S x z → joined S y z → z∈S i)
    (ε : ℝ) (hε : 0 < ε) (hn : threshold ε ≤ Fintype.card α) :
    (Fintype.card ι : ℝ) < ε * (Fintype.card α : ℝ)^2 := by
  classical
  let G : SimpleGraph α :=
    { Adj := fun x y => x ≠ y ∧ joined S x y
      symm := ⟨fun _ _ ⟨hn,i,hx,hy⟩ => ⟨hn.symm,i,hy,hx⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  choose tri hsub hcard using fun i => exists_subset_card_eq (s := S i) (n := 3) (by rw [hfour]; decide)
  choose a ha b hb hab using fun i => one_lt_card.mp (show 1 < (tri i).card by rw [hcard]; decide)
  have hinj : Function.Injective tri := by
    intro i j h
    exact hlin i j _ _ (hsub i (ha i)) (hsub i (hb i))
      (hsub j (h ▸ ha i)) (hsub j (h ▸ hb i)) (hab i)
  have hpair : Function.Injective (fun i => (a i,b i)) := by
    intro i j h
    have haeq : a i = a j := congrArg Prod.fst h
    have hbeq : b i = b j := congrArg Prod.snd h
    exact hlin i j _ _ (hsub i (ha i)) (hsub i (hb i))
      (haeq ▸ hsub j (ha j)) (hbeq ▸ hsub j (hb j)) (hab i)
  have hcap : (Fintype.card ι : ℝ) ≤ (Fintype.card α : ℝ)^2 := by
    exact_mod_cast (by simpa [pow_two] using Fintype.card_le_of_injective _ hpair :
      Fintype.card ι ≤ Fintype.card α^2)
  by_contra! dense
  let D := Finset.univ.image tri
  have far : G.FarFromTriangleFree ε := by
    apply farFromTriangleFree_of_disjoint_triangles D
    · intro t ht
      obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      exact mem_cliqueFinset_iff.mpr ⟨fun x hx y hy hxy => ⟨hxy,i,hsub i hx,hsub i hy⟩,hcard i⟩
    · intro s hs t ht hne x hx y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hs
      obtain ⟨j,_,rfl⟩ := mem_image.mp ht
      by_contra hxy
      exact hne (congrArg tri (hlin i j _ _ (hsub i hx.1) (hsub i hy.1)
        (hsub j hx.2) (hsub j hy.2) hxy))
    · simpa [D,card_image_of_injective _ hinj] using dense
  have hcover : G.cliqueFinset 3 ⊆ Finset.univ.biUnion (fun i => (S i).powersetCard 3) := by
    intro t ht
    obtain ⟨hcl,h3⟩ := mem_cliqueFinset_iff.mp ht
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < t.card by omega)
    obtain ⟨_,i,hxi,hyi⟩ := hcl hx hy hxy
    refine mem_biUnion.mpr ⟨i,mem_univ _,mem_powersetCard.mpr ⟨?_,h3⟩⟩
    intro z hz
    by_cases hxz : x=z
    · exact hxz ▸ hxi
    by_cases hyz : y=z
    · exact hyz ▸ hyi
    exact hclose i x y z hxi hyi hxy (hcl hx hz hxz).2 (hcl hy hz hyz).2
  have hub : (G.cliqueFinset 3).card ≤ 4*Fintype.card ι := calc
    _ ≤ _ := card_le_card hcover
    _ ≤ _ := card_biUnion_le
    _ = _ := by simp [card_powersetCard,hfour,mul_comm]
  have hmany := far.le_card_cliqueFinset
  have hUR : ((G.cliqueFinset 3).card : ℝ) ≤ 4*(Fintype.card ι : ℝ) := by exact_mod_cast hub
  have hδ := triangleRemovalBound_pos hε
  have hlarge : 4 / triangleRemovalBound ε < (Fintype.card α : ℝ) :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast (show ⌈4 / triangleRemovalBound ε⌉₊ < Fintype.card α by exact hn))
  have hpos : (0:ℝ) < Fintype.card α := (div_pos (by norm_num) hδ).trans hlarge
  have hbig := mul_lt_mul_of_pos_right ((div_lt_iff₀ hδ).mp hlarge) (sq_pos_of_pos hpos)
  nlinarith only [hmany,hUR,hcap,hbig]

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Every projective plane has a point outside the quadric, expressed with
the three independent homogeneous vectors generating its linear lift. -/
def NoPlane (Q : QuadraticForm ℝ V) : Prop :=
  ∀ f : Fin 3 → V, LinearIndependent ℝ f →
    ∃ p ∈ Submodule.span ℝ (Set.range f), Q p ≠ 0

/-- The span of pairwise polar-orthogonal vectors is totally null, provided
diagonal pairings vanish too. -/
private theorem null_span (Q : QuadraticForm ℝ V) (s : Set V)
    (horth : ∀ x∈s, ∀ y∈s, Q.polarBilin x y = 0) :
    ∀ x ∈ Submodule.span ℝ s, Q x = 0 := by
  intro x hx
  have row (u) (hu : u∈s) : Submodule.span ℝ s ≤ (Q.polarBilin u).ker :=
    Submodule.span_le.mpr (fun y hy => horth u hu y hy)
  have col : Submodule.span ℝ s ≤ (Q.polarBilin.flip x).ker :=
    Submodule.span_le.mpr (fun u hu => row u hu hx)
  have hd : Q.polarBilin x x = 0 := col hx
  change QuadraticMap.polar Q x x = 0 at hd
  rw [QuadraticMap.polar_self,two_nsmul] at hd
  linarith

private theorem polar_of_null (Q : QuadraticForm ℝ V) {L : Submodule ℝ V}
    (hL : ∀ w∈L, Q w = 0) {a b : V} (ha : a∈L) (hb : b∈L) : Q.polarBilin a b = 0 := by
  change Q (a+b) - Q a - Q b = 0
  simp [hL a ha,hL b hb,hL _ (L.add_mem ha hb)]

/-- Three pairwise joined null points lie on the first generator, in homogeneous
coordinates. Only the first two representatives need to be independent. -/
theorem triangle_on_generator (Q : QuadraticForm ℝ V) (hQ : NoPlane Q)
    (L M N : Submodule ℝ V)
    (hL : ∀ w∈L, Q w=0) (hM : ∀ w∈M, Q w=0) (hN : ∀ w∈N, Q w=0)
    {x y z : V} (hx : x∈L) (hy : y∈L) (hxy : LinearIndependent ℝ ![x,y])
    (hxM : x∈M) (hzM : z∈M) (hyN : y∈N) (hzN : z∈N) : z∈L := by
  by_contra hz
  have hspan : Submodule.span ℝ (Set.range ![x,y]) ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i <;> assumption
  have hi : LinearIndependent ℝ ![z,x,y] :=
    linearIndependent_finCons.mpr ⟨hxy,fun h => hz (hspan h)⟩
  obtain ⟨p,hp,hnp⟩ := hQ ![z,x,y] hi
  apply hnp
  apply null_span Q _ _ p hp
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  fin_cases i <;> fin_cases j <;> first
    | exact polar_of_null Q hL (by assumption) (by assumption)
    | exact polar_of_null Q hM (by assumption) (by assumption)
    | exact polar_of_null Q hN (by assumption) (by assumption)

private theorem pair_spans {L : Submodule ℝ V} (hdim : Module.finrank ℝ L = 2)
    {x y : V} (hx : x∈L) (hy : y∈L) (hxy : LinearIndependent ℝ ![x,y]) :
    Submodule.span ℝ ({x,y} : Set V) = L := by
  have := Module.finite_of_finrank_pos (show 0 < Module.finrank ℝ L by omega)
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ (rfl | rfl)
    · exact hx
    · exact hy
  · rw [← Matrix.range_cons_cons_empty x y ![], finrank_span_eq_card hxy, hdim]
    rfl

/-- Three distinct projective zeros on a line force the whole line to vanish.
This algebraic lemma is independent of the absence of projective planes. -/
theorem line_null_of_three (Q : QuadraticForm ℝ V) {L : Submodule ℝ V}
    (hdim : Module.finrank ℝ L = 2) {x y z : V} (hx : x ∈ L) (hy : y ∈ L) (hz : z ∈ L)
    (hxy : LinearIndependent ℝ ![x,y]) (hzx : LinearIndependent ℝ ![z,x])
    (hzy : LinearIndependent ℝ ![z,y]) (hQx : Q x = 0) (hQy : Q y = 0) (hQz : Q z = 0) :
    ∀ w∈L, Q w = 0 := by
  have he := pair_spans hdim hx hy hxy
  have formula (a b : ℝ) : Q (a • x + b • y) = a*b*Q.polarBilin x y := by
    calc
      _ = Q (a • x) + Q (b • y) + Q.polarBilin (a • x) (b • y) := by
        change _ = _ + _ + (Q (a • x + b • y) - Q (a • x) - Q (b • y))
        ring
      _ = _ := by simp [Q.map_smul, hQx,hQy]; ring
  obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.mp (he.symm ▸ hz)
  have ha : a ≠ 0 := by
    rintro rfl
    exact (linearIndependent_fin2.mp hzy).2 b (by simpa using hab)
  have hb : b ≠ 0 := by
    rintro rfl
    exact (linearIndependent_fin2.mp hzx).2 a (by simpa using hab)
  rw [← hab,formula] at hQz
  have hpolar := (mul_eq_zero.mp hQz).resolve_left (mul_ne_zero ha hb)
  intro w hw
  obtain ⟨a',b',rfl⟩ := Submodule.mem_span_pair.mp (he.symm ▸ hw)
  simp [formula,hpolar]

/-- All selected four-point projective lines contained in a plane-free real
quadric are uniformly sparse. T contains one homogeneous representative per
point. Ambient dimension, form and choice of lines do not enter the threshold. -/
theorem sparse_generators (ε : ℝ) (hε : 0 < ε)
    (Q : QuadraticForm ℝ V) (hQ : NoPlane Q) (T : Finset V)
    (hrep : ∀ x∈T, ∀ y∈T, x≠y → LinearIndependent ℝ ![x,y])
    (L : Finset (Submodule ℝ V))
    (hdim : ∀ l∈L, Module.finrank ℝ l = 2)
    (hnull : ∀ l∈L, ∀ x∈l, Q x=0)
    (hfour : ∀ l∈L, (T.filter (·∈l)).card=4)
    (hn : threshold ε ≤ T.card) : (L.card : ℝ) < ε*(T.card : ℝ)^2 := by
  classical
  let S := fun l : L => Finset.univ.filter (fun x : T => (x:V) ∈ l.val)
  have hS (l : L) : (S l).card = 4 := by
    have he : (S l).image Subtype.val = T.filter (·∈l.val) := by
      ext x
      simp [S]
      tauto
    simpa [← he,card_image_of_injective _ Subtype.val_injective] using hfour l.val l.property
  have hline (l : L) (x y : T) (hx : x∈S l) (hy : y∈S l) (hne : x≠y) :
      Submodule.span ℝ (Set.range ![(x:V),(y:V)]) = l.val := by
    rw [Matrix.range_cons_cons_empty]
    exact pair_spans (hdim l.val l.property) (mem_filter.mp hx).2 (mem_filter.mp hy).2
      (hrep x x.property y y.property (Subtype.val_injective.ne hne))
  have linear (i j : L) (x y : T) (hxi : x∈S i) (hyi : y∈S i) (hxj : x∈S j)
      (hyj : y∈S j) (hne : x≠y) : i=j := Subtype.ext ((hline i x y hxi hyi hne).symm.trans
        (hline j x y hxj hyj hne))
  have closed : ∀ (i : L) (x y z : T), x∈S i → y∈S i → x≠y →
      joined S x z → joined S y z → z∈S i := by
    intro l x y z hx hy hne ⟨m,hxm,hzm⟩ ⟨n,hyn,hzn⟩
    exact mem_filter.mpr ⟨mem_univ _, triangle_on_generator Q hQ l.val m.val n.val
      (hnull l.val l.property) (hnull m.val m.property) (hnull n.val n.property)
      (mem_filter.mp hx).2 (mem_filter.mp hy).2 (hrep x x.property y y.property (Subtype.val_injective.ne hne))
      (mem_filter.mp hxm).2 (mem_filter.mp hzm).2 (mem_filter.mp hyn).2 (mem_filter.mp hzn).2⟩
  simpa only [Fintype.card_coe] using sparse_blocks S hS linear closed ε hε
    (by simpa only [Fintype.card_coe] using hn)

/-- It is enough that at least three of the four marked points on each
selected projective line lie on the quadric. -/
theorem sparse_three_marks (ε : ℝ) (hε : 0 < ε)
    (Q : QuadraticForm ℝ V) (hQ : NoPlane Q) (T : Finset V)
    (hrep : ∀ x∈T, ∀ y∈T, x≠y → LinearIndependent ℝ ![x,y])
    (L : Finset (Submodule ℝ V)) (hdim : ∀ l∈L, Module.finrank ℝ l = 2)
    (hthree : ∀ l∈L, 3 ≤ (T.filter (fun x => x∈l ∧ Q x=0)).card)
    (hfour : ∀ l∈L, (T.filter (·∈l)).card=4)
    (hn : threshold ε ≤ T.card) : (L.card : ℝ) < ε*(T.card : ℝ)^2 := by
  apply sparse_generators ε hε Q hQ T hrep L hdim _ hfour hn
  intro l hl
  obtain ⟨A,hsub,hcard⟩ := Finset.exists_subset_card_eq (hthree l hl)
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := Finset.card_eq_three.mp hcard
  have get (w) (hw : w ∈ ({x,y,z}:Finset V)) := mem_filter.mp (hsub hw)
  have hx := get x (by simp)
  have hy := get y (by simp)
  have hz := get z (by simp)
  exact line_null_of_three Q (hdim l hl) hx.2.1 hy.2.1 hz.2.1
    (hrep x hx.1 y hy.1 hxy) (hrep z hz.1 x hx.1 hxz.symm) (hrep z hz.1 y hy.1 hyz.symm)
    hx.2.2 hy.2.2 hz.2.2

/-- The cardinality of the entire set of qualifying projective lines, as
opposed to a preselected family. Finiteness is proved by spanning from pairs. -/
theorem four_line_count (ε : ℝ) (hε : 0 < ε)
    (Q : QuadraticForm ℝ V) (hQ : NoPlane Q) (T : Finset V)
    (hrep : ∀ x∈T, ∀ y∈T, x≠y → LinearIndependent ℝ ![x,y])
    (hn : threshold ε ≤ T.card) :
    ({l : Submodule ℝ V | Module.finrank ℝ l = 2 ∧ (T.filter (·∈l)).card = 4 ∧
      3 ≤ (T.filter (fun x => x∈l ∧ Q x=0)).card}.ncard : ℝ) < ε*(T.card : ℝ)^2 := by
  classical
  let L := {l : Submodule ℝ V | Module.finrank ℝ l = 2 ∧ (T.filter (·∈l)).card = 4 ∧
    3 ≤ (T.filter (fun x => x∈l ∧ Q x=0)).card}
  let spanPair := fun p : V × V => Submodule.span ℝ ({p.1,p.2} : Set V)
  have hfin : L.Finite := by
    apply ((T ×ˢ T).image spanPair).finite_toSet.subset
    intro l hl
    obtain ⟨hdim,hfour,_⟩ := hl
    obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp
      (show 1 < (T.filter (·∈l)).card by rw [hfour]; decide)
    obtain ⟨hxT,hxl⟩ := mem_filter.mp hx
    obtain ⟨hyT,hyl⟩ := mem_filter.mp hy
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hxT,hyT⟩,
      pair_spans hdim hxl hyl (hrep x hxT y hyT hne)⟩
  have mem (l : Submodule ℝ V) (hl : l∈hfin.toFinset) := hfin.mem_toFinset.mp hl
  change (L.ncard : ℝ) < _
  rw [Set.ncard_eq_toFinset_card L hfin]
  exact sparse_three_marks ε hε Q hQ T hrep hfin.toFinset (fun l hl => (mem l hl).1)
    (fun l hl => (mem l hl).2.2) (fun l hl => (mem l hl).2.1) hn

/-- Distinct points represented in one affine chart automatically give distinct
projective directions, as required by the generator estimate. -/
theorem chart_representatives (h : V →ₗ[ℝ] ℝ) {x y : V} (hx : h x = 1) (hy : h y = 1)
    (hne : x ≠ y) : LinearIndependent ℝ ![x,y] := by
  rw [linearIndependent_fin2]
  change y ≠ 0 ∧ ∀ c : ℝ, c • y ≠ x
  constructor
  · rintro rfl
    simp at hy
  · intro c hc
    have hc' := congrArg h hc
    have h1 : c = 1 := by simpa [hx,hy] using hc'
    exact hne (by simpa [h1] using hc.symm)

/-- info: 'NullLines.sparse_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sparse_blocks

/-- info: 'NullLines.triangle_on_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms triangle_on_generator

/-- info: 'NullLines.sparse_generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sparse_generators

/-- info: 'NullLines.sparse_three_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sparse_three_marks

/-- info: 'NullLines.four_line_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms four_line_count

end
end NullLines
