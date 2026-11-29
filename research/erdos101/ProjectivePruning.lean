import FormalConjectures.ErdosProblems.«101»
import Mathlib

/-! Deletion in a linear family of four-element supports, specialized to the exact
four-point lines in Erdős problem 101. -/
namespace ProjectivePruning
open Finset EuclideanGeometry
open scoped Classical
noncomputable section
variable {α β ι : Type*}

/-- In a linear four-uniform family, prescribed deleted vertices each cost at most
floor((n-1)/3) whole supports. Each pair of distinct vertices identifies at most one edge. -/
theorem delete_linear_four [DecidableEq α] (X K : Finset α) (E : Finset β) (s : β → Finset α) (hK : K ⊆ X)
    (hs : ∀ e ∈ E, s e ⊆ X) (hfour : ∀ e ∈ E, (s e).card=4)
    (hlin : ∀ e ∈ E, ∀ f ∈ E, ∀ x ∈ s e, ∀ y ∈ s e, x≠y → x∈s f → y∈s f → e=f) :
    (E.filter (fun e => ∃ x ∈ K, x ∈ s e)).card ≤ K.card*((X.card-1)/3) := by
  let pencil (x : α) := E.filter (fun e => x ∈ s e)
  have per (x : α) (hx : x∈K) : (pencil x).card ≤ (X.card-1)/3 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<3)).mpr
    let other (e : β) := (s e).erase x
    have size (e : β) (he : e∈pencil x) : (other e).card=3 := by
      change ((s e).erase x).card=3
      rw [card_erase_of_mem (mem_filter.mp he).2,hfour _ (mem_filter.mp he).1]
    have dis : (pencil x : Set β).PairwiseDisjoint other := by
      intro e he f hf hef
      apply disjoint_left.mpr
      intro y hy hz
      exact hef (hlin _ (mem_filter.mp he).1 _ (mem_filter.mp hf).1 _ (mem_filter.mp he).2
        _ (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm (mem_filter.mp hf).2 (mem_erase.mp hz).2)
    have sub : (pencil x).biUnion other ⊆ X.erase x := by
      intro y hy
      obtain ⟨e,he,hye⟩ := mem_biUnion.mp hy
      obtain ⟨hyx,hys⟩ := mem_erase.mp hye
      exact mem_erase.mpr ⟨hyx,hs e (mem_filter.mp he).1 hys⟩
    calc
      _ = ∑ e ∈ pencil x, (other e).card := by rw [sum_const_nat size]
      _ = ((pencil x).biUnion other).card := (card_biUnion dis).symm
      _ ≤ (X.erase x).card := card_le_card sub
      _ = _ := card_erase_of_mem (hK hx)
  have sub : E.filter (fun e => ∃ x ∈ K, x ∈ s e) ⊆ K.biUnion pencil := by
    intro e he
    obtain ⟨hE,x,hx,hs⟩ := mem_filter.mp he
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hE,hs⟩⟩
  calc
    _ ≤ (K.biUnion pencil).card := card_le_card sub
    _ ≤ ∑ x ∈ K, (pencil x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ K, (X.card-1)/3 := sum_le_sum per
    _ = _ := by simp

def trace (T : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) := T.filter (fun p => p∈L)

private theorem trace_card (T : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :
    (trace T L).card = ((L : Set ℝ²) ∩ (T : Set ℝ²)).ncard := by
  have he : (↑(trace T L) : Set ℝ²) = (L : Set ℝ²) ∩ (T : Set ℝ²) := by
    ext x
    simp [trace,and_comm]
  rw [←he,Set.ncard_coe_finset]

private theorem span_eq {L : AffineSubspace ℝ ℝ²} (hl : ∃ a b : ℝ², L = line[ℝ,a,b])
    {x y : ℝ²} (hx : x∈L) (hy : y∈L) (hne : x≠y) : line[ℝ,x,y]=L := by
  obtain ⟨a,b,rfl⟩ := hl
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy hne

private theorem rich_iff (T : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :
    L ∈ linesWithPointsFor 4 (T : Set ℝ²) ↔
      (∃ a b : ℝ², L=line[ℝ,a,b]) ∧ (trace T L).card=4 := by
  constructor
  · rintro ⟨⟨a,_,b,_,_,he⟩,h4⟩
    exact ⟨⟨a,b,he.symm⟩,(trace_card T L).trans h4⟩
  · rintro ⟨hl,h4⟩
    obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (show 1<(trace T L).card by omega)
    exact ⟨⟨x,(mem_filter.mp hx).1,y,(mem_filter.mp hy).1,hne,
      span_eq hl (mem_filter.mp hx).2 (mem_filter.mp hy).2 hne⟩,(trace_card T L).symm.trans h4⟩

private theorem finite_four (T : Finset ℝ²) : (linesWithPointsFor 4 (T : Set ℝ²)).Finite := by
  let all := (T ×ˢ T).image (fun p => line[ℝ,p.1,p.2])
  apply all.finite_toSet.subset
  intro L hL
  obtain ⟨⟨a,ha,b,hb,_,he⟩,_⟩ := hL
  exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,he⟩

def four (T : Finset ℝ²) := (finite_four T).toFinset

theorem mem_four {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} :
    L ∈ four T ↔ L ∈ linesWithPointsFor 4 (T : Set ℝ²) := (finite_four T).mem_toFinset

theorem four_card (T : Finset ℝ²) : (four T).card = (linesWithPointsFor 4 (T : Set ℝ²)).ncard :=
  Set.ncard_eq_toFinset_card _ (finite_four T) |>.symm

/-- The cap-to-trace implication follows @barislabs's note #189753. -/
private theorem at_most_four {T : Finset ℝ²} (cap : NonCollinearFor 5 (T : Set ℝ²))
    {L : AffineSubspace ℝ ℝ²} (hl : ∃ a b : ℝ², L=line[ℝ,a,b]) : (trace T L).card ≤ 4 := by
  obtain ⟨a,b,rfl⟩ := hl
  by_contra! h
  obtain ⟨U,hs,hfive⟩ := exists_subset_card_eq (show 5 ≤ (trace T line[ℝ,a,b]).card by omega)
  apply cap (U : Set ℝ²) (coe_subset.mpr (hs.trans (filter_subset ..))) U.finite_toSet (by simpa using hfive)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a,b -ᵥ a,?_⟩
  intro x hx
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (mem_filter.mp (hs hx)).2
  exact ⟨t,ht.symm⟩

/-- The surviving four-point lines are exactly the old carriers avoiding all deleted marks. -/
theorem four_after_deletion (T K : Finset ℝ²) (cap : NonCollinearFor 5 (T : Set ℝ²)) :
    four (T \ K) = (four T).filter (fun L => ¬∃ x ∈ K, x∈trace T L) := by
  ext L
  have sub : trace (T \ K) L ⊆ trace T L := filter_subset_filter _ sdiff_subset
  simp only [mem_filter,mem_four,rich_iff]
  constructor
  · rintro ⟨hl,h4⟩
    have hc : (trace T L).card ≤ (trace (T\K) L).card := h4 ▸ at_most_four cap hl
    have he := eq_of_subset_of_card_le sub hc
    refine ⟨⟨hl,he ▸ h4⟩,?_⟩
    rintro ⟨x,hx,hy⟩
    rw [←he] at hy
    exact (mem_sdiff.mp (mem_filter.mp hy).1).2 hx
  · rintro ⟨⟨hl,h4⟩,hn⟩
    refine ⟨hl,?_⟩
    have he : trace (T\K) L = trace T L := Subset.antisymm sub (by
      intro x hx
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hx).1,fun h => hn ⟨x,h,hx⟩⟩,(mem_filter.mp hx).2⟩)
    rw [he,h4]

/-- Exact Erdős 101 line counts. The floor is taken separately for each deleted vertex. -/
theorem erdos101_deletion (T K : Finset ℝ²) (hK : K⊆T) (cap : NonCollinearFor 5 (T : Set ℝ²)) :
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤
      (linesWithPointsFor 4 ((T\K : Finset ℝ²) : Set ℝ²)).ncard + K.card*((T.card-1)/3) := by
  have hspec (L) (hl : L∈four T) := (rich_iff T L).mp (mem_four.mp hl)
  have h := delete_linear_four T K (four T) (trace T) hK (fun _ _ => filter_subset ..)
    (fun L hl => (hspec L hl).2) (by
      intro L hL M hM x hx y hy hxy hx' hy'
      exact (span_eq (hspec L hL).1 (mem_filter.mp hx).2 (mem_filter.mp hy).2 hxy).symm.trans
        (span_eq (hspec M hM).1 (mem_filter.mp hx').2 (mem_filter.mp hy').2 hxy))
  let P := (four T).filter (fun L => ∃ x ∈ K, x ∈ trace T L)
  have hP : P.card ≤ K.card*((T.card-1)/3) := by
    apply (card_le_card ?_).trans h
    intro L hL
    exact mem_filter.mpr (mem_filter.mp hL)
  have he : four T \ P = four (T\K) := by
    rw [four_after_deletion T K cap]
    ext L
    simp only [P,mem_sdiff,mem_filter]
    exact ⟨fun ⟨h,hn⟩ => ⟨h,fun hg => hn ⟨h,hg⟩⟩,
      fun ⟨h,hn⟩ => ⟨h,fun hg => hn hg.2⟩⟩
  have hh := card_sdiff_add_card_eq_card (show P ⊆ four T from filter_subset ..)
  rw [he] at hh
  rw [←four_card,←four_card,←hh]
  exact Nat.add_le_add_left hP _

/-- A model counts each source point once when at least one permitted output lies in T.
Taking the relation to encode a projectivity also allows fixed or moving matches to be chosen. -/
def matchCount (rel : ℝ² → ι → ℝ² → ℝ² → Prop) (T : Finset ℝ²) (p : ℝ²) (g : ι) :=
  (T.filter (fun x => ∃ y ∈ T, rel p g x y)).card

theorem matches_mono (rel : ℝ² → ι → ℝ² → ℝ² → Prop) {S T : Finset ℝ²} (h : S⊆T) (p : ℝ²) (g : ι) :
    matchCount rel S p g ≤ matchCount rel T p g := by
  apply card_le_card
  intro x hx
  obtain ⟨hx,y,hy,hr⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h hx,y,h hy,hr⟩

/-- A center is marked at reciprocal threshold j if any model matches at least |T|/j roots. -/
def marked (rel : ℝ² → ι → ℝ² → ℝ² → Prop) (T : Finset ℝ²) (j : ℕ) :=
  T.filter (fun p => ∃ g, T.card ≤ j*matchCount rel T p g)

/-- A uniform o(n) bound on marked centers yields arbitrarily large dense configurations
in which every center matches fewer than |S|/j roots for every model, for each chosen j.
The retained four-line density loses at most a factor of two, uniformly in j. -/
theorem prune_all_scales (rel : ℝ² → ι → ℝ² → ℝ² → Prop)
    (hsparse : ∀ j b : ℕ, 0<j → 0<b → ∃ N : ℕ, ∀ T : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) → b*(marked rel T j).card ≤ T.card)
    (c : ℕ) (hc : 0<c)
    (hdense : ∀ N : ℕ, ∃ T : Finset ℝ², N ≤ T.card ∧ NonCollinearFor 5 (T : Set ℝ²) ∧
      T.card^2 ≤ c*(linesWithPointsFor 4 (T : Set ℝ²)).ncard) :
    ∀ j N : ℕ, 0<j → ∃ S : Finset ℝ², N ≤ S.card ∧ NonCollinearFor 5 (S : Set ℝ²) ∧
      S.card^2 ≤ (2*c)*(linesWithPointsFor 4 (S : Set ℝ²)).ncard ∧
      ∀ p ∈ S, ∀ g : ι, j*matchCount rel S p g < S.card := by
  intro j N hj
  obtain ⟨M,hM⟩ := hsparse (2*j) (2*c) (by positivity) (by positivity)
  obtain ⟨T,hT,hcap,hD⟩ := hdense (max M (2*N))
  let K := marked rel T (2*j)
  let S := T \ K
  have hK : K⊆T := filter_subset .. 
  have hST : S⊆T := sdiff_subset
  have hk : (2*c)*K.card ≤ T.card := hM T ((le_max_left ..).trans hT) hcap
  have hkn : 2*K.card ≤ T.card :=
    (Nat.mul_le_mul_right _ (show 2 ≤ 2*c by omega)).trans hk
  have hsum : S.card+K.card=T.card := card_sdiff_add_card_eq_card hK
  have hsize : T.card ≤ 2*S.card := by omega
  have hN : 2*N ≤ T.card := (le_max_right ..).trans hT
  refine ⟨S,by omega,hcap.subset hST,?_,?_⟩
  · let loss := K.card*((T.card-1)/3)
    have hdel : (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤
        (linesWithPointsFor 4 (S : Set ℝ²)).ncard + loss := erdos101_deletion T K hK hcap
    have hcost : (2*c)*loss ≤ T.card^2 := calc
      _ = ((2*c)*K.card)*((T.card-1)/3) := (Nat.mul_assoc ..).symm
      _ ≤ T.card*T.card := Nat.mul_le_mul hk ((Nat.div_le_self ..).trans (Nat.sub_le ..))
      _ = _ := (sq _).symm
    apply (Nat.pow_le_pow_left (card_le_card hST) 2).trans
    have hbound := Nat.mul_le_mul_left (2*c) hdel
    nlinarith only [hD,hbound,hcost]
  · intro p hp g
    have hpk : p∉K := (mem_sdiff.mp hp).2
    have hgood : 2*j*matchCount rel T p g < T.card := by
      by_contra! h
      exact hpk (mem_filter.mpr ⟨hST hp,g,h⟩)
    have hmon := Nat.mul_le_mul_left j (matches_mono rel hST p g)
    rw [Nat.mul_assoc] at hgood
    omega

open Asymptotics Filter

/-- Failure of the original little-o statement yields arbitrarily large finite witnesses
at one fixed reciprocal density. The supremum step follows @ubuwaits's R1 argument. -/
theorem dense_of_failure (hfail : ¬ (type_of% @Erdos101.erdos_101)) :
    ∃ c : ℕ, 0<c ∧ ∀ N : ℕ, ∃ T : Finset ℝ², N ≤ T.card ∧ NonCollinearFor 5 (T : Set ℝ²) ∧
      T.card^2 ≤ c*(linesWithPointsFor 4 (T : Set ℝ²)).ncard := by
  by_contra hd
  apply hfail
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨c,hc⟩ := exists_nat_gt (1/ε)
  have hc' : (0:ℝ)<c := lt_trans (by positivity) hc
  have hεc : 1≤(c:ℝ)*ε := (div_le_iff₀ hε).mp hc.le
  have small : ∃ N : ℕ, ∀ T : Finset ℝ², N≤T.card → NonCollinearFor 5 (T : Set ℝ²) →
      c*(linesWithPointsFor 4 (T : Set ℝ²)).ncard < T.card^2 := by
    by_contra! h
    exact hd ⟨c,by exact_mod_cast hc',h⟩
  obtain ⟨N,hN⟩ := small
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (sq_nonneg _)]
  have hmax : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε*(n:ℝ)^2⌋₊ := by
    apply csSup_le'
    rintro _ ⟨S,hcard,hfin,hcap,rfl⟩
    let T := hfin.toFinset
    have hset : (T : Set ℝ²)=S := hfin.coe_toFinset
    have hT : T.card=n := (Set.ncard_eq_toFinset_card S hfin).symm.trans hcard
    have hh := hN T (hT ▸ hn) (hset ▸ hcap)
    rw [hset,hT] at hh
    have hcast : (c:ℝ)*(linesWithPointsFor 4 S).ncard ≤ (n:ℝ)^2 := by exact_mod_cast hh.le
    apply Nat.le_floor
    apply le_of_mul_le_mul_left (a := (c:ℝ)) _ hc'
    calc
      _ ≤ (n:ℝ)^2 := hcast
      _ = 1*(n:ℝ)^2 := by simp
      _ ≤ ((c:ℝ)*ε)*(n:ℝ)^2 := mul_le_mul_of_nonneg_right hεc (sq_nonneg _)
      _ = _ := by ring
  exact (Nat.cast_le.mpr hmax).trans (Nat.floor_le (mul_nonneg hε.le (sq_nonneg _)))

/-- Conditional normal form for a counterexample to the exact original statement.
Along the chosen sequence the maximum match fraction is less than 1/(j+1). -/
theorem counterexample_sequence (rel : ℝ² → ι → ℝ² → ℝ² → Prop)
    (hsparse : ∀ j b : ℕ, 0<j → 0<b → ∃ N : ℕ, ∀ T : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) → b*(marked rel T j).card ≤ T.card)
    (hfail : ¬ (type_of% @Erdos101.erdos_101)) :
    ∃ c : ℕ, 0<c ∧ ∃ S : ℕ → Finset ℝ², ∀ j : ℕ, j+1 ≤ (S j).card ∧
      NonCollinearFor 5 (S j : Set ℝ²) ∧
      (S j).card^2 ≤ c*(linesWithPointsFor 4 (S j : Set ℝ²)).ncard ∧
      ∀ p ∈ S j, ∀ g : ι, (j+1)*matchCount rel (S j) p g < (S j).card := by
  obtain ⟨c,hc,hd⟩ := dense_of_failure hfail
  have h (j : ℕ) := prune_all_scales rel hsparse c hc hd (j+1) (j+1) (by omega)
  choose S hS using h
  exact ⟨2*c,by positivity,S,hS⟩

/-- info: 'ProjectivePruning.erdos101_deletion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms erdos101_deletion

/-- info: 'ProjectivePruning.prune_all_scales' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prune_all_scales

/-- info: 'ProjectivePruning.counterexample_sequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms counterexample_sequence

end
end ProjectivePruning
