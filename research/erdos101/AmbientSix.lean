import ProjectivePruning
import Mathlib

/-! Outside a small exceptional family, every pair on every retained four-point
line has many common neighbors in the original four-line graph. -/
namespace AmbientSix
open Finset SimpleGraph TripartiteFromTriangles EuclideanGeometry
open scoped Classical
noncomputable section
variable {α ι : Type*}

section Finite
variable [Fintype α]

def completions (D : Finset (α × α × α)) (e : α × α × α) : Finset α :=
  univ.filter fun z => (∃ b, (e.1,b,z) ∈ D) ∧ ∃ a, (a,e.2.1,z) ∈ D

/-- A dense edge-disjoint tripartite triangle family has a recorded first pair
with many completions in its tripartite graph. The graph and removal bound are
from Mathlib. The clique cover adapts @ubuwaits’s tripartite counting argument
in @yves-pires’s merged Erdős 101 bounded-ratio proof (PR 38197). -/
theorem popular_pair [Nonempty α] (D : Finset (α × α × α)) [ExplicitDisjoint D]
    (ν : ℝ) (hν : 0 < ν) (hd : ν*(Fintype.card α : ℝ)^2 ≤ D.card) :
    ∃ e ∈ D, triangleRemovalBound (ν/9)*(Fintype.card α : ℝ) ≤ (completions D e).card := by
  classical
  have hn : (0:ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hpos : (0:ℝ) < (D.card:ℝ) := (show 0 < ν*(Fintype.card α : ℝ)^2 by positivity).trans_le hd
  have hD : D.Nonempty := card_pos.mp (Nat.cast_pos.mp hpos)
  obtain ⟨e,he,hm⟩ := exists_max_image D (fun e => (completions D e).card) hD
  have hemb : D.card ≤ (Fintype.card α)^2 := by
    have h := card_le_card_of_injOn (s:=D) (t:=(univ : Finset (α × α)))
      (fun v : α × α × α => (v.1,v.2.1)) (fun _ _ => mem_univ _) (by
        rintro ⟨x,y,z⟩ hx ⟨x',y',z'⟩ hy eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact congrArg (fun w => (x,y,w)) (ExplicitDisjoint.inj₂ hx hy))
    simpa [sq] using h
  let img (v : α × α × α) := (completions D v).image
    (fun z => toTriangle (v.1,v.2.1,z))
  have hcover : (graph D).cliqueFinset 3 ⊆ D.biUnion img := by
    intro s hs
    obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := SimpleGraph.is3Clique_iff.mp (mem_cliqueFinset_iff.mp hs)
    obtain ⟨x,y,z,heq,hxy,hxz,hyz⟩ := graph_triple hij hik hjk
    obtain ⟨z',hz'⟩ := Graph.in₀₁_iff.mp hxy
    exact mem_biUnion.mpr ⟨(x,y,z'),hz',mem_image.mpr ⟨z,mem_filter.mpr
      ⟨mem_univ _,Graph.in₀₂_iff.mp hxz,Graph.in₁₂_iff.mp hyz⟩,heq⟩⟩
  have hupper : ((graph D).cliqueFinset 3).card ≤ (Fintype.card α)^2*(completions D e).card := calc
    _ ≤ _ := (card_le_card hcover).trans Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ D, (completions D e).card := sum_le_sum fun v hv => card_image_le.trans (hm v hv)
    _ = D.card*(completions D e).card := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hemb
  have hfar : (graph D).FarFromTriangleFree (ν/9) := by
    apply farFromTriangleFree
    push_cast
    calc _ = ν*(Fintype.card α : ℝ)^2 := by ring
         _ ≤ _ := hd
  have hlow : triangleRemovalBound (ν/9)*(Fintype.card α : ℝ)^3 ≤ ((graph D).cliqueFinset 3).card := by
    apply le_trans _ hfar.le_card_cliqueFinset
    gcongr
    simp only [Fintype.card_sum]
    omega
  refine ⟨e,he,le_of_mul_le_mul_right (a:=(Fintype.card α : ℝ)^2) ?_ (by positivity)⟩
  calc _ = triangleRemovalBound (ν/9)*(Fintype.card α : ℝ)^3 := by ring
       _ ≤ _ := hlow
       _ ≤ _ := by rw [mul_comm]; exact_mod_cast hupper

def joined (F : Finset ι) (s : ι → Finset α) (x y : α) : Prop :=
  x ≠ y ∧ ∃ i ∈ F, x ∈ s i ∧ y ∈ s i

def outside (F : Finset ι) (s : ι → Finset α) (i : ι) (x y : α) : Finset α :=
  univ.filter fun z => z ∉ s i ∧ joined F s x z ∧ joined F s y z

def bad (F : Finset ι) (s : ι → Finset α) (η : ℝ) : Finset ι :=
  F.filter fun i => ∃ x ∈ s i, ∃ y ∈ s i, x ≠ y ∧
    ((outside F s i x y).card : ℝ) < η * Fintype.card α

private theorem mem_outside (F : Finset ι) (s : ι → Finset α) (i : ι) (x y z : α) :
    z ∈ outside F s i x y ↔ z ∉ s i ∧ joined F s x z ∧ joined F s y z := by
  simp [outside]

private theorem mem_bad (F : Finset ι) (s : ι → Finset α) (η : ℝ) (i : ι) :
    i ∈ bad F s η ↔ i ∈ F ∧ ∃ x ∈ s i, ∃ y ∈ s i, x ≠ y ∧
      ((outside F s i x y).card : ℝ) < η * Fintype.card α := by
  simp only [bad,mem_filter]

def LinearFamily (F : Finset ι) (s : ι → Finset α) : Prop :=
  ∀ i ∈ F, ∀ j ∈ F, ∀ x ∈ s i, ∀ y ∈ s i, x ≠ y → x ∈ s j → y ∈ s j → i=j

/-- In a linear four-uniform family, fewer than νn² members have even one pair
with fewer than ηn common neighbors outside that member. The joins use all of F. -/
theorem all_six (ν : ℝ) (hν : 0 < ν) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ {α ι : Type*} [Fintype α] (F : Finset ι)
    (s : ι → Finset α), N ≤ Fintype.card α → LinearFamily F s →
    (∀ i ∈ F, (s i).card=4) →
    ((bad F s η).card : ℝ) < ν*(Fintype.card α : ℝ)^2 := by
  let δ := triangleRemovalBound (ν/9)
  have hδ : 0<δ := triangleRemovalBound_pos (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (8/δ)
  refine ⟨δ/2,by positivity,N,?_⟩
  intro α ι _ F s hn hlin hfour
  classical
  have hn' : 8/δ < (Fintype.card α : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
  have hn₀ : (0:ℝ) < Fintype.card α := lt_trans (by positivity) hn'
  have : Nonempty α := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hn₀)
  by_contra! hd
  let B := bad F s (δ/2)
  have witnesses (i : B) : ∃ x ∈ s i.val, ∃ y ∈ s i.val, x≠y ∧
      ((outside F s i.val x y).card : ℝ) < δ/2*Fintype.card α :=
    (mem_filter.mp i.property).2
  choose x hx y hy hxy hbad using witnesses
  have third (i : B) : ∃ z ∈ s i.val, x i ≠ z ∧ y i ≠ z := by
    by_contra! h
    have hs : s i.val ⊆ {x i, y i} := by
      intro z hz
      by_cases he : x i=z
      · simp [←he]
      · simp [←h z hz he]
    have hc := card_le_card hs
    rw [hfour i.val (mem_filter.mp i.property).1,card_pair (hxy i)] at hc
    omega
  choose z hz hxz hyz using third
  let tr (i : B) := (x i,y i,z i)
  let D := univ.image tr
  have idOf {i j : B} {a b : α} (hab : a ≠ b)
      (hai : a∈s i.val) (hbi : b∈s i.val) (haj : a∈s j.val) (hbj : b∈s j.val) : i=j :=
    Subtype.ext (hlin i.val (mem_filter.mp i.property).1 j.val (mem_filter.mp j.property).1
      a hai b hbi hab haj hbj)
  have idx {i j : B} (ex : x i = x j) (ey : y i = y j) : i=j :=
    idOf (hxy i) (hx i) (hy i) (ex ▸ hx j) (ey ▸ hy j)
  have inj : Function.Injective tr := fun i j h => idx (congrArg Prod.fst h)
    (congrArg (fun t : α × α × α => t.2.1) h)
  have spec {a b c : α} (h : (a,b,c)∈D) : ∃ i : B, x i=a ∧ y i=b ∧ z i=c := by
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    exact ⟨i,congrArg Prod.fst hi,congrArg (fun t : α × α × α => t.2.1) hi,
      congrArg (fun t : α × α × α => t.2.2) hi⟩
  have : ExplicitDisjoint D := {
    inj₀ := by
      intro a b c a' h h'
      obtain ⟨i,ei,eb,ec⟩ := spec h
      obtain ⟨j,ej,eb',ec'⟩ := spec h'
      have hid := idOf (hyz i) (hy i) (hz i) ((eb.trans eb'.symm) ▸ hy j) ((ec.trans ec'.symm) ▸ hz j)
      exact ei.symm.trans ((congrArg x hid).trans ej)
    inj₁ := by
      intro a b c b' h h'
      obtain ⟨i,ea,ei,ec⟩ := spec h
      obtain ⟨j,ea',ej,ec'⟩ := spec h'
      have hid := idOf (hxz i) (hx i) (hz i) ((ea.trans ea'.symm) ▸ hx j) ((ec.trans ec'.symm) ▸ hz j)
      exact ei.symm.trans ((congrArg y hid).trans ej)
    inj₂ := by
      intro a b c c' h h'
      obtain ⟨i,ea,eb,ei⟩ := spec h
      obtain ⟨j,ea',eb',ej⟩ := spec h'
      exact ei.symm.trans ((congrArg z (idx (ea.trans ea'.symm) (eb.trans eb'.symm))).trans ej) }
  have hcD : D.card=B.card := by simp [D,card_image_of_injective _ inj]
  obtain ⟨e,he,hrich⟩ := popular_pair D ν hν (hcD ▸ hd)
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  have hcontain : completions D (tr i) ⊆ s i.val ∪ outside F s i.val (x i) (y i) := by
    intro v hv
    by_cases hvi : v ∈ s i.val
    · exact mem_union_left _ hvi
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hv).2
    obtain ⟨b,hb⟩ := h₁
    obtain ⟨a,ha⟩ := h₂
    obtain ⟨j,ex,_,ez⟩ := spec hb
    obtain ⟨k,_,ey,ez'⟩ := spec ha
    change x j = x i at ex
    change y k = y i at ey
    refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hvi,?_,?_⟩)
    · exact ⟨fun h => hvi (h ▸ hx i),j.val,(mem_filter.mp j.property).1,ex ▸ hx j,ez ▸ hz j⟩
    · exact ⟨fun h => hvi (h ▸ hy i),k.val,(mem_filter.mp k.property).1,ey ▸ hy k,ez' ▸ hz k⟩
  have hcount := (card_le_card hcontain).trans (card_union_le ..)
  rw [hfour i.val (mem_filter.mp i.property).1] at hcount
  have hupper : ((completions D (tr i)).card : ℝ) ≤ 4+(outside F s i.val (x i) (y i)).card := by
    exact_mod_cast hcount
  have hbudget := (div_lt_iff₀ hδ).mp hn'
  change δ*(Fintype.card α : ℝ) ≤ _ at hrich
  linarith only [hbudget,hbad i,hupper,hrich,mul_comm (Fintype.card α : ℝ) δ]

end Finite

section Plane
open ProjectivePruning

/-- The ambient common four-line neighbors external to the entire carrier L. -/
def external (T : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) (x y : ℝ²) : Finset ℝ² :=
  T.filter fun z => z∉L ∧ line[ℝ,x,z] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
    line[ℝ,y,z] ∈ linesWithPointsFor 4 (T : Set ℝ²)

def badLines (T : Finset ℝ²) (η : ℝ) : Finset (AffineSubspace ℝ ℝ²) :=
  (four T).filter fun L => ∃ x ∈ T, x∈L ∧ ∃ y ∈ T, y∈L ∧ x ≠ y ∧
    ((external T L x y).card : ℝ) < η*T.card

private def marks (T : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) : Finset T :=
  univ.filter fun p => p.val∈L

private lemma mem_marks {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} {x : T} :
    x ∈ marks T L ↔ x.val∈L := by simp [marks]

private lemma carrier_eq {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} (hL : L∈four T)
    {x y : ℝ²} (hx : x∈L) (hy : y∈L) (hne : x≠y) : line[ℝ,x,y]=L := by
  obtain ⟨⟨a,_,b,_,_,he⟩,_⟩ := mem_four.mp hL
  rw [←he] at hx hy ⊢
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy hne

private lemma linear_marks (T : Finset ℝ²) : LinearFamily (four T) (marks T) := by
  intro L hL M hM x hx y hy hxy hx' hy'
  have hne : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
  exact (carrier_eq hL (mem_marks.mp hx) (mem_marks.mp hy) hne).symm.trans
    (carrier_eq hM (mem_marks.mp hx') (mem_marks.mp hy') hne)

private lemma four_marks (T : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) (hL : L∈four T) :
    (marks T L).card = 4 := by
  let emb : T ↪ ℝ² := Function.Embedding.subtype _
  have he : (marks T L).map emb = T.filter fun x => x ∈ L := by
    ext p
    constructor
    · intro hp
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hp
      exact mem_filter.mpr ⟨x.property,mem_marks.mp hx⟩
    · intro hp
      obtain ⟨hp,hpL⟩ := mem_filter.mp hp
      exact mem_map.mpr ⟨⟨p,hp⟩,mem_marks.mpr hpL,rfl⟩
  calc (marks T L).card = ((marks T L).map emb).card := (card_map ..).symm
       _ = (T.filter fun x => x∈L).card := congrArg Finset.card he
       _ = 4 := ?_
  have hset : ((↑(T.filter fun x => x∈L)) : Set ℝ²) = (L : Set ℝ²) ∩ (T : Set ℝ²) := by
    ext x; simp [and_comm]
  rw [←Set.ncard_coe_finset,hset]
  exact (mem_four.mp hL).2

private lemma joined_four {T : Finset ℝ²} {x y : T} (h : joined (four T) (marks T) x y) :
    line[ℝ,x.val,y.val] ∈ linesWithPointsFor 4 (T : Set ℝ²) := by
  obtain ⟨hne,L,hL,hx,hy⟩ := h
  rw [carrier_eq hL (mem_marks.mp hx) (mem_marks.mp hy) (fun e => hne (Subtype.ext e))]
  exact mem_four.mp hL

private lemma badLines_subset (T : Finset ℝ²) (η : ℝ) :
    badLines T η ⊆ bad (four T) (marks T) η := by
  intro L hL
  obtain ⟨hL,x,hx,hxL,y,hy,hyL,hxy,hlow⟩ := mem_filter.mp hL
  let a : T := ⟨x,hx⟩
  let b : T := ⟨y,hy⟩
  have hedge : (outside (four T) (marks T) L a b).card ≤ (external T L x y).card := by
    apply card_le_card_of_injOn Subtype.val _ (fun _ _ _ _ h => Subtype.ext h)
    intro z hz
    obtain ⟨h₁,h₂,h₃⟩ := (mem_outside _ _ _ _ _ _).mp hz
    exact mem_filter.mpr ⟨z.property,fun h => h₁ (mem_marks.mpr h),joined_four h₂,joined_four h₃⟩
  exact (mem_bad _ _ _ _).mpr ⟨hL,a,mem_marks.mpr hxL,b,mem_marks.mpr hyL,
    fun h => hxy (congrArg Subtype.val h),by
      rw [Fintype.card_coe]
      exact (Nat.cast_le.mpr hedge).trans_lt hlow⟩

/-- Uniform ambient all-six-pairs theorem for the exact four-point lines of
Erdős 101. A finite configuration may also have lines carrying five or more points. -/
theorem all_six_lines (ν : ℝ) (hν : 0<ν) :
    ∃ η : ℝ, 0<η ∧ ∃ N : ℕ, ∀ T : Finset ℝ², N≤T.card →
      ((badLines T η).card : ℝ) < ν*(T.card : ℝ)^2 := by
  obtain ⟨η,hη,N,h⟩ := all_six ν hν
  refine ⟨η,hη,N,?_⟩
  intro T hT
  have hb := h (four T) (marks T) (by simpa using hT) (linear_marks T) (four_marks T)
  exact (Nat.cast_le.mpr (card_le_card (badLines_subset T η))).trans_lt (by simpa using hb)

/-- Outside E every one of the six pairs on each carrier has at least ηn
ambient common neighbors off that carrier, with both joining lines four-rich. -/
theorem all_six_outside_exception (ν : ℝ) (hν : 0<ν) :
    ∃ η : ℝ, 0<η ∧ ∃ N : ℕ, ∀ T : Finset ℝ², N≤T.card →
      ∃ E ⊆ four T, (E.card : ℝ) < ν*(T.card : ℝ)^2 ∧
        ∀ L ∈ four T, L ∉ E → ∀ x ∈ T, x ∈ L → ∀ y ∈ T, y ∈ L → x ≠ y →
          η*T.card ≤ ((external T L x y).card : ℝ) := by
  obtain ⟨η,hη,N,h⟩ := all_six_lines ν hν
  refine ⟨η,hη,N,?_⟩
  intro T hT
  refine ⟨badLines T η,filter_subset ..,h T hT,?_⟩
  intro L hL hgood x hx hxL y hy hyL hxy
  by_contra! hlow
  exact hgood (mem_filter.mpr ⟨hL,x,hx,hxL,y,hy,hyL,hxy,hlow⟩)

end Plane

/-- info: 'AmbientSix.popular_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms popular_pair
/-- info: 'AmbientSix.all_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms all_six
/-- info: 'AmbientSix.all_six_lines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms all_six_lines
/-- info: 'AmbientSix.all_six_outside_exception' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms all_six_outside_exception

end
end AmbientSix
