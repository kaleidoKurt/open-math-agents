import PopularShiftEnergy

/-! Energy of a finite union of classes with bounded nonzero difference multiplicities. -/
namespace ConvexEnergy
open Finset PopularShiftEnergy
open scoped Classical Pointwise Combinatorics.Additive
noncomputable section

variable {G ι : Type*} [AddCommGroup G]

theorem energy_of_differences (A : Finset G) (k : ℕ)
    (h : ∀ v : G, v ≠ 0 → (differences A v).card ≤ k) :
    E[A] ≤ (k+1)*A.card^2 := by
  let D := insert 0 ((A ×ˢ A).image fun p => p.1-p.2)
  have hD (x : G) (hx : x ∈ A) (y : G) (hy : y ∈ A) : x-y ∈ D :=
    mem_insert_of_mem (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩)
  have hsum : ∑ v ∈ D, (differences A v).card = A.card^2 := by
    have hm : (↑(A ×ˢ A) : Set (G × G)).MapsTo (fun p => p.1-p.2) D := by
      rintro ⟨x,y⟩ hxy
      exact hD _ (mem_product.mp hxy).1 _ (mem_product.mp hxy).2
    simpa only [differences,card_product,sq] using (card_eq_sum_card_fiberwise hm).symm
  have hzero : (differences A 0).card ≤ A.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (mem_product.mp (mem_filter.mp hp).1).1
    · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq he
      obtain rfl : a=b := sub_eq_zero.mp (mem_filter.mp hp).2
      obtain rfl : c=d := sub_eq_zero.mp (mem_filter.mp hq).2
      exact Prod.ext he he
  rw [energy_differences A A D hD]
  calc
    _ ≤ ∑ v ∈ D, (k*(differences A v).card + if v=0 then A.card^2 else 0) := by
      apply sum_le_sum
      intro v _
      by_cases hv : v=0
      · subst v
        simp only [if_true]
        exact (Nat.mul_self_le_mul_self hzero).trans (by simp [sq])
      · simpa [hv] using Nat.mul_le_mul_right (differences A v).card (h v hv)
    _ = _ := by simp [sum_add_distrib,←mul_sum,hsum,D,Nat.add_mul]

def sums (A B : Finset G) (z : G) := ((A ×ˢ B).filter fun p => p.1+p.2=z).card

private theorem energy_on (A B U : Finset G) (hU : A+B ⊆ U) :
    E[A,B] = ∑ z ∈ U, sums A B z ^ 2 := by
  rw [addEnergy_eq_sum_sq']
  apply sum_subset hU
  intro z _ hz
  have hempty : ((A ×ˢ B).filter fun p => p.1+p.2=z) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro p hp he
    exact hz (he ▸ add_mem_add (mem_product.mp hp).1 (mem_product.mp hp).2)
  simp [hempty]

def piece (T : Finset G) (color : G → ι) (i : ι) := T.filter fun x => color x=i

private theorem split_energy (T B : Finset G) (I : Finset ι) (color : G → ι)
    (hI : ∀ x ∈ T, color x ∈ I) :
    E[T,B] ≤ I.card * ∑ i ∈ I, E[piece T color i,B] := by
  let U := T+B
  have hrep (z : G) : sums T B z = ∑ i ∈ I, sums (piece T color i) B z := by
    let P := (T ×ˢ B).filter fun p => p.1+p.2=z
    have hm : (P : Set (G × G)).MapsTo (fun p => color p.1) I :=
      fun p hp => hI p.1 (mem_product.mp (mem_filter.mp hp).1).1
    change P.card = _
    rw [card_eq_sum_card_fiberwise hm]
    apply sum_congr rfl
    intro i _
    apply congrArg Finset.card
    ext p
    simp only [P,mem_filter,mem_product,piece]
    tauto
  have hpart (i : ι) : piece T color i + B ⊆ U :=
    Finset.add_subset_add (filter_subset _ _) Subset.rfl
  rw [energy_on T B U Subset.rfl]
  calc
    _ ≤ ∑ z ∈ U, I.card * ∑ i ∈ I, sums (piece T color i) B z^2 := by
      apply sum_le_sum
      intro z _
      rw [hrep]
      simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) I 1 (fun i => sums (piece T color i) B z)
    _ = _ := by
      rw [←mul_sum,sum_comm]
      simp_rw [←energy_on _ _ U (hpart _)]

/-- The union pays the square of the number of colors, including for classes of unequal sizes. -/
theorem partition_energy (T : Finset G) (I : Finset ι) (color : G → ι) (k : ℕ)
    (hI : ∀ x ∈ T, color x ∈ I)
    (h : ∀ i ∈ I, ∀ v : G, v ≠ 0 → (differences (piece T color i) v).card ≤ k) :
    E[T] ≤ (k+1)*I.card^2*T.card^2 := by
  let A := piece T color
  have hsum : ∑ i ∈ I, (A i).card = T.card := (card_eq_sum_card_fiberwise (f:=color) hI).symm
  have hm (i : ι) (hi : i∈I) (j : ι) (hj : j∈I) :
      E[A j,A i] ≤ (k+1)*(A j).card*(A i).card := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ ≤ E[A j]*E[A i] := mixed_energy_sq_le _ _
      _ ≤ ((k+1)*(A j).card^2)*((k+1)*(A i).card^2) :=
        Nat.mul_le_mul (energy_of_differences _ k (h j hj)) (energy_of_differences _ k (h i hi))
      _ = _ := by ring
  calc
    _ ≤ I.card * ∑ i ∈ I, E[A i,T] := split_energy T T I color hI
    _ ≤ I.card * ∑ i ∈ I, I.card * ∑ j ∈ I, (k+1)*(A j).card*(A i).card := by
      gcongr with i hi
      rw [addEnergy_comm]
      exact (split_energy T (A i) I color hI).trans
        (Nat.mul_le_mul_left _ (sum_le_sum fun j hj => hm i hi j hj))
    _ = _ := by simp_rw [←sum_mul,←mul_sum,hsum]; ring

def triples [Module ℝ G] (T : Finset G) (t : ℝ) :=
  (T ×ˢ T).filter fun p => (1-t) • p.1+t • p.2 ∈ T

/-- This counts all ordered pairs, including the diagonal. -/
theorem triples_sq [Module ℝ G] (T : Finset G) (t : ℝ) (ht₀ : t≠0) (ht₁ : t≠1) :
    (triples T t).card^2 ≤ T.card*E[T] := by
  let f := (LinearEquiv.smulOfNeZero ℝ G (1-t) (sub_ne_zero.mpr ht₁.symm)).toAddEquiv
  let g := (LinearEquiv.smulOfNeZero ℝ G t ht₀).toAddEquiv
  let A := T.image f
  let B := T.image g
  have hcard : (triples T t).card ≤ ((A ×ˢ B).filter fun p => p.1+p.2 ∈ T).card := by
    apply card_le_card_of_injOn (fun p : G × G => (f p.1,g p.2))
    · intro p hp
      obtain ⟨hab,hs⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ (mem_product.mp hab).1,
        mem_image_of_mem _ (mem_product.mp hab).2⟩,hs⟩
    · exact (f.injective.prodMap g.injective).injOn
  have hm : E[A,B] ≤ E[T] := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    simpa only [A,B,energy_image,sq] using mixed_energy_sq_le A B
  exact (Nat.pow_le_pow_left hcard 2).trans ((card_sq_le_card_mul_addEnergy A B T).trans
    (Nat.mul_le_mul_left _ hm))

/-- Uniform in every nontrivial real affine division and valid in every dimension. -/
theorem partition_triples_sq [Module ℝ G] (T : Finset G) (I : Finset ι)
    (color : G → ι) (k : ℕ) (hI : ∀ x ∈ T, color x ∈ I)
    (h : ∀ i ∈ I, ∀ v : G, v ≠ 0 → (differences (piece T color i) v).card ≤ k)
    (t : ℝ) (ht₀ : t≠0) (ht₁ : t≠1) :
    (triples T t).card^2 ≤ (k+1)*I.card^2*T.card^3 := calc
  _ ≤ T.card * E[T] := triples_sq T t ht₀ ht₁
  _ ≤ T.card*((k+1)*I.card^2*T.card^2) :=
    Nat.mul_le_mul_left _ (partition_energy T I color k hI h)
  _ = _ := by ring

/-- A line support with a nontrivial menu witness can be identified by its two distinct endpoints. -/
theorem support_count [Module ℝ G] (T : Finset G) (menu : Finset ℝ)
    (F : Finset (Finset G)) (hT : ∀ l ∈ F, l ⊆ T)
    (hlinear : ∀ l ∈ F, ∀ l' ∈ F, ∀ a ∈ l, ∀ b ∈ l, a ≠ b → a ∈ l' → b ∈ l' → l=l')
    (hw : ∀ l ∈ F, ∃ t ∈ menu, ∃ a ∈ l, ∃ b ∈ l, a ≠ b ∧ (1-t) • a+t • b ∈ l) :
    F.card ≤ ∑ t ∈ menu, (triples T t).card := by
  let records := menu.sigma (fun t => triples T t)
  have pick (l : Finset G) (hl : l ∈ F) : ∃ z ∈ records, z.2.1 ∈ l ∧ z.2.2 ∈ l ∧ z.2.1 ≠ z.2.2 := by
    obtain ⟨t,ht,a,ha,b,hb,hab,hc⟩ := hw l hl
    exact ⟨⟨t,(a,b)⟩,mem_sigma.mpr ⟨ht,mem_filter.mpr ⟨mem_product.mpr
      ⟨hT l hl ha,hT l hl hb⟩,hT l hl hc⟩⟩,ha,hb,hab⟩
  choose f hf using pick
  have : Nonempty (Σ _ : ℝ, G × G) := ⟨⟨0,0,0⟩⟩
  let g (l : Finset G) := if hl : l ∈ F then f l hl else Classical.arbitrary _
  have he (l : Finset G) (hl : l ∈ F) : g l = f l hl := dif_pos hl
  have hcard : F.card ≤ records.card := by
    apply card_le_card_of_injOn g
    · intro l hl
      rw [he l hl]
      exact (hf l hl).1
    · intro l hl l' hl' hsame
      rw [he l hl,he l' hl'] at hsame
      obtain ⟨_,ha,hb,hab⟩ := hf l hl
      obtain ⟨_,ha',hb',_⟩ := hf l' hl'
      rw [←hsame] at ha' hb'
      exact hlinear l hl l' hl' _ ha _ hb hab ha' hb'
  simpa [records] using hcard

/-- The factor 36 in the square accounts for all six unordered pairs of a four-point support. -/
theorem marked_pairs_sq [Module ℝ G] (T : Finset G) (I : Finset ι) (color : G → ι)
    (k : ℕ) (hI : ∀ x ∈ T, color x ∈ I)
    (h : ∀ i ∈ I, ∀ v : G, v ≠ 0 → (differences (piece T color i) v).card ≤ k)
    (menu : Finset ℝ) (ht : ∀ t ∈ menu, t≠0 ∧ t≠1)
    (F : Finset (Finset G)) (hT : ∀ l ∈ F, l ⊆ T) (hfour : ∀ l ∈ F, l.card=4)
    (hlinear : ∀ l ∈ F, ∀ l' ∈ F, ∀ a ∈ l, ∀ b ∈ l, a ≠ b → a ∈ l' → b ∈ l' → l=l')
    (hw : ∀ l ∈ F, ∃ t ∈ menu, ∃ a ∈ l, ∃ b ∈ l, a ≠ b ∧ (1-t) • a+t • b ∈ l) :
    (F.biUnion (fun l => l.powersetCard 2)).card^2 ≤
      36*(k+1)*menu.card^2*I.card^2*T.card^3 := by
  have hcnt := support_count T menu F hT hlinear hw
  have htr (t : ℝ) (ht' : t ∈ menu) : (triples T t).card^2 ≤ T.card*E[T] :=
    triples_sq T t (ht t ht').1 (ht t ht').2
  have hS : F.card^2 ≤ menu.card^2*(T.card*E[T]) := calc
    _ ≤ (∑ t ∈ menu, (triples T t).card)^2 := Nat.pow_le_pow_left hcnt 2
    _ ≤ menu.card * ∑ t ∈ menu, (triples T t).card^2 := by
      simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) menu 1 (fun t => (triples T t).card)
    _ ≤ menu.card * ∑ _t ∈ menu, T.card*E[T] := Nat.mul_le_mul_left _ (sum_le_sum htr)
    _ = _ := by simp [sq,mul_assoc]
  have hpairs : (F.biUnion fun l => l.powersetCard 2).card ≤ 6*F.card := calc
    _ ≤ ∑ l ∈ F, (l.powersetCard 2).card := card_biUnion_le
    _ = ∑ _l ∈ F, 6 := by
      apply sum_congr rfl
      intro l hl
      rw [card_powersetCard,hfour l hl]
      decide
    _ = _ := by simp [mul_comm]
  calc
    _ ≤ (6*F.card)^2 := Nat.pow_le_pow_left hpairs 2
    _ = 36*F.card^2 := by ring
    _ ≤ 36*(menu.card^2*(T.card*E[T])) := Nat.mul_le_mul_left _ hS
    _ ≤ 36*(menu.card^2*(T.card*((k+1)*I.card^2*T.card^2))) := by
      gcongr
      exact partition_energy T I color k hI h
    _ = _ := by ring

/-- The exact marked-pair hypotheses used in the logarithmic reduction: the full four-point
ambient trace is available inside X. The energy and the menu need only control X. -/
theorem full_trace_pairs_sq [Module ℝ G] (T X : Finset G) (hXT : X ⊆ T)
    (I : Finset ι) (color : G → ι) (k : ℕ) (hI : ∀ x ∈ X, color x ∈ I)
    (h : ∀ i ∈ I, ∀ v : G, v ≠ 0 → (differences (piece X color i) v).card ≤ k)
    (menu : Finset ℝ) (ht : ∀ t ∈ menu, t≠0 ∧ t≠1)
    (F : Finset (Finset G)) (hF : F ⊆ X.powersetCard 2)
    (htrace : ∀ e ∈ F, (T.filter (fun z => z ∈ affineSpan ℝ (e : Set G))).card=4 ∧
       T.filter (fun z => z ∈ affineSpan ℝ (e : Set G)) ⊆ X)
    (hw : ∀ e ∈ F, let l := T.filter (fun z => z ∈ affineSpan ℝ (e : Set G))
      ∃ t ∈ menu, ∃ a ∈ l, ∃ b ∈ l, a ≠ b ∧ (1-t) • a+t • b ∈ l) :
    F.card^2 ≤ 36*(k+1)*menu.card^2*I.card^2*X.card^3 := by
  let trace (e : Finset G) := T.filter fun z => z ∈ affineSpan ℝ (e : Set G)
  let lines := F.image trace
  have pair_line (a b : G) {e : Finset G} (he : e ∈ F) (ha : a ∈ trace e) (hb : b ∈ trace e)
      (hab : a ≠ b) : line[ℝ,a,b] = affineSpan ℝ (e : Set G) := by
    obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp (hF he)).2
    rw [coe_insert,coe_singleton]
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne
      (by simpa using (mem_filter.mp ha).2) (by simpa using (mem_filter.mp hb).2) hab
  have hsub : F ⊆ lines.biUnion (fun l => l.powersetCard 2) := by
    intro e he
    obtain ⟨heX,h2⟩ := mem_powersetCard.mp (hF he)
    exact mem_biUnion.mpr ⟨trace e,mem_image_of_mem _ he,mem_powersetCard.mpr ⟨fun a ha =>
      mem_filter.mpr ⟨hXT (heX ha),subset_affineSpan ℝ _ ha⟩,h2⟩⟩
  apply (Nat.pow_le_pow_left (card_le_card hsub) 2).trans
  apply marked_pairs_sq X I color k hI h menu ht lines
  · rintro l hl
    obtain ⟨e,he,rfl⟩ := mem_image.mp hl
    exact (htrace e he).2
  · rintro l hl
    obtain ⟨e,he,rfl⟩ := mem_image.mp hl
    exact (htrace e he).1
  · intro l hl l' hl' a ha b hb hab ha' hb'
    obtain ⟨e,he,rfl⟩ := mem_image.mp hl
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hl'
    exact congrArg (fun L : AffineSubspace ℝ G => T.filter (fun z => z ∈ L))
      ((pair_line a b he ha hb hab).symm.trans (pair_line a b hf ha' hb' hab))
  · rintro l hl
    obtain ⟨e,he,rfl⟩ := mem_image.mp hl
    exact hw e he

/-- An integer test for the strict n^(19/10) bound on pairs. -/
theorem powers_budget (pairs k m L n : ℕ)
    (hc : pairs^2 ≤ 36*(k+1)*m^2*L^2*n^3)
    (hg : (36*(k+1)*m^2*L^2)^5 < n^4) :
    pairs^10 < n^19 := by
  have hn : 0 < n := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hg
  calc
    _ = (pairs^2)^5 := by ring
    _ ≤ (36*(k+1)*m^2*L^2*n^3)^5 := Nat.pow_le_pow_left hc 5
    _ = (36*(k+1)*m^2*L^2)^5*n^15 := by ring
    _ < n^4*n^15 := Nat.mul_lt_mul_of_pos_right hg (pow_pos hn _)
    _ = _ := by ring

/-- A local geometric condition sufficient for the marked pairs of one transversal.
The coloring and menu may depend on both X and F. -/
def SmallMenu [Module ℝ G] (T X : Finset G) (F : Finset (Finset G)) : Prop :=
  ∃ (I : Finset ℕ) (color : G → ℕ) (k : ℕ) (menu : Finset ℝ),
    (∀ x ∈ X, color x ∈ I) ∧
    (∀ i ∈ I, ∀ v : G, v ≠ 0 → (differences (piece X color i) v).card ≤ k) ∧
    (∀ t ∈ menu, t≠0 ∧ t≠1) ∧
    (∀ e ∈ F, let l := T.filter (fun z => z ∈ affineSpan ℝ (e : Set G))
      ∃ t ∈ menu, ∃ a ∈ l, ∃ b ∈ l, a ≠ b ∧ (1-t) • a+t • b ∈ l) ∧
    (36*(k+1)*menu.card^2*I.card^2)^5 < T.card^4

/-- The same strict exponents and ambient cardinality as the registered logarithmic H2. -/
theorem small_menu_budget [Module ℝ G] (T X : Finset G) (F : Finset (Finset G))
    (hXT : X ⊆ T) (hF : F ⊆ X.powersetCard 2)
    (htrace : ∀ e ∈ F, (T.filter (fun z => z ∈ affineSpan ℝ (e : Set G))).card=4 ∧
       T.filter (fun z => z ∈ affineSpan ℝ (e : Set G)) ⊆ X)
    (hmenu : SmallMenu T X F) : F.card^10 < T.card^19 := by
  obtain ⟨I,color,k,menu,hI,h,ht,hw,hg⟩ := hmenu
  apply powers_budget F.card k menu.card I.card T.card _ hg
  apply (full_trace_pairs_sq T X hXT I color k hI h menu ht F hF htrace hw).trans
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_le_card hXT) 3)

/-- info: 'ConvexEnergy.partition_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms partition_energy

/-- info: 'ConvexEnergy.triples_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms triples_sq

/-- info: 'ConvexEnergy.partition_triples_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms partition_triples_sq

/-- info: 'ConvexEnergy.marked_pairs_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms marked_pairs_sq

/-- info: 'ConvexEnergy.full_trace_pairs_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms full_trace_pairs_sq

/-- info: 'ConvexEnergy.small_menu_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms small_menu_budget

end
end ConvexEnergy
