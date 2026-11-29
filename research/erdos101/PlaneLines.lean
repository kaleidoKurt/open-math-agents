import Mathlib

/-! Counting qualifying lines after a graph partition and testing planar
polynomials on a baseline and concurrent lines. -/

namespace PlaneLines
open Finset MvPolynomial
open scoped Classical
noncomputable section

variable {α ι : Type*}

/-- A charge consisting of at least two points on a carrier identifies that carrier. -/
private theorem card_le_of_charges (lines : Finset ι) (tags : Finset (Finset α))
    (carrier : ι → Set α)
    (unique : ∀ i∈lines, ∀ j∈lines, ∀ x∈carrier i, ∀ y∈carrier i,
      x≠y → x∈carrier j → y∈carrier j → i=j)
    (size : ∀ t∈tags, 2 ≤ t.card)
    (charge : ∀ i∈lines, ∃ t∈tags, (t:Set α) ⊆ carrier i) :
    lines.card ≤ tags.card := by
  classical
  choose t ht hsub using fun i : lines => charge i.val i.property
  let f := fun i : lines => (⟨t i,ht i⟩ : tags)
  have inj : Function.Injective f := by
    intro i j heq
    have he : t i = t j := congrArg Subtype.val heq
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (size (t i) (ht i))
    exact Subtype.ext (unique i i.property j j.property x (hsub i hx) y (hsub i hy) hxy
      (hsub j (he ▸ hx)) (hsub j (he ▸ hy)))
  simpa using Fintype.card_le_of_injective f inj

/-- Charge each selected line to an unordered bad marked pair, or to a part
of size at least two fully contained in the carrier. No equitability is required. -/
theorem line_count (lines : Finset ι) (bad parts : Finset (Finset α))
    (marks : ι → Finset α) (carrier : ι → Set α)
    (hmarks : ∀ i∈lines, (marks i:Set α) ⊆ carrier i)
    (hunique : ∀ i∈lines, ∀ j∈lines, ∀ x∈carrier i, ∀ y∈carrier i,
      x≠y → x∈carrier j → y∈carrier j → i=j)
    (hbad : ∀ e∈bad, e.card = 2) (hparts : ∀ A∈parts, 2 ≤ A.card)
    (hgood : ∀ i∈lines, (∀ e∈bad, ¬e⊆marks i) → ∃ A∈parts, (A:Set α) ⊆ carrier i) :
    lines.card ≤ bad.card + parts.card := by
  classical
  apply (card_le_of_charges lines (bad ∪ parts) carrier hunique _ _).trans (card_union_le ..)
  · intro A hA
    obtain h | h := mem_union.mp hA
    · exact (hbad A h).ge
    · exact hparts A h
  · intro i hi
    by_cases h : ∃ e∈bad, e⊆marks i
    · obtain ⟨e,he,hem⟩ := h
      exact ⟨e,mem_union_left _ he,fun x hx => hmarks i hi (hem hx)⟩
    · push Not at h
      obtain ⟨A,hA,hsub⟩ := hgood i hi h
      exact ⟨A,mem_union_right _ hA,hsub⟩

/-- Convert exceptional part-pairs into an explicit point-pair budget. Each
unordered exceptional pair of parts may be listed in either orientation. -/
theorem bad_pair_budget (I : Finset ι) (part : ι → Finset α) (mixed : Finset (ι×ι))
    (bad : Finset (Finset α)) (m : ℕ)
    (hm : ∀ i∈I, (part i).card ≤ m)
    (hindices : ∀ p∈mixed, p.1∈I ∧ p.2∈I)
    (hbad : ∀ e∈bad, (∃ i∈I, e∈(part i).powersetCard 2) ∨
      ∃ p∈mixed, ∃ x∈part p.1, ∃ y∈part p.2, e={x,y}) :
    bad.card ≤ I.card*m.choose 2 + mixed.card*m^2 := by
  classical
  let row := fun i => (part i).powersetCard 2
  let cross := fun p : ι×ι => ((part p.1) ×ˢ (part p.2)).image
    (fun q : α×α => ({q.1,q.2} : Finset α))
  have hcover : bad ⊆ I.biUnion row ∪ mixed.biUnion cross := by
    intro e he
    obtain ⟨i,hi,h⟩ | ⟨p,hp,x,hx,y,hy,rfl⟩ := hbad e he
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i,hi,h⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,
        mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩⟩)
  have hrow : (I.biUnion row).card ≤ I.card*m.choose 2 := calc
    _ ≤ ∑ i∈I, (row i).card := card_biUnion_le
    _ ≤ ∑ _i∈I, m.choose 2 := sum_le_sum fun i hi => by
      simpa [row] using Nat.choose_le_choose 2 (hm i hi)
    _ = _ := by simp
  have hcross : (mixed.biUnion cross).card ≤ mixed.card*m^2 := calc
    _ ≤ ∑ p∈mixed, (cross p).card := card_biUnion_le
    _ ≤ ∑ _p∈mixed, m^2 := sum_le_sum fun p hp =>
      (card_image_le (s := (part p.1) ×ˢ (part p.2))).trans (by
        rw [card_product,pow_two]
        exact Nat.mul_le_mul (hm _ (hindices p hp).1) (hm _ (hindices p hp).2))
    _ = _ := by simp
  exact ((card_le_card hcover).trans (card_union_le ..)).trans (Nat.add_le_add hrow hcross)

/-- Incidence uniqueness in any real affine space supplies the abstract
counting hypothesis directly for genuine supporting lines. -/
theorem affine_line_count {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    (lines : Finset (AffineSubspace ℝ P)) (bad parts : Finset (Finset P))
    (marks : AffineSubspace ℝ P → Finset P)
    (hl : ∀ L∈lines, ∃ a b : P, L = line[ℝ,a,b])
    (hm : ∀ L∈lines, (marks L:Set P) ⊆ L)
    (hb : ∀ e∈bad, e.card=2) (hp : ∀ A∈parts, 2 ≤ A.card)
    (hg : ∀ L∈lines, (∀ e∈bad, ¬e⊆marks L) → ∃ A∈parts, (A:Set P) ⊆ L) :
    lines.card ≤ bad.card + parts.card := by
  apply line_count lines bad parts marks (fun L => (L:Set P)) hm _ hb hp hg
  intro L hL M hM x hx y hy hxy hxM hyM
  obtain ⟨a,b,rfl⟩ := hl L hL
  obtain ⟨c,d,rfl⟩ := hl M hM
  exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy hxy).symm.trans
    (affineSpan_pair_eq_of_mem_of_mem_of_ne hxM hyM hxy)

/-- Interpret the polynomial in the first coordinate as a univariate
polynomial with coefficients in the second coordinate; specialize that coordinate. -/
private theorem specialize (F : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    (((finSuccEquiv ℝ 1 F).map (eval (fun _ : Fin 1 => y))).eval x) = eval ![x,y] F := by
  let e := eval (fun _ : Fin 1 => y)
  calc
    _ = e ((finSuccEquiv ℝ 1 F).eval (C x)) := by
      simpa only [e,eval_C] using Polynomial.eval_map_apply (p := finSuccEquiv ℝ 1 F) e (C x)
    _ = _ := by
      have h := eval_polynomial_eval_finSuccEquiv (x := fun _ : Fin 1 => y) F (C x)
      have hxy : (fun i => Fin.cases x (fun _ : Fin 1 => y) i) = ![x,y] := by
        funext i
        fin_cases i <;> rfl
      simpa only [e,eval_C,hxy] using h

/-- At most totalDegree distinct graph lines x=my+b and one horizontal
baseline can lie in the zero set of a nonzero real bivariate polynomial.
The root encoding is adapted from @ubuwaits's planar cubic bound in Erdos101.R1. -/
theorem graph_lines_with_baseline (F : MvPolynomial (Fin 2) ℝ) (hF : F ≠ 0)
    (graphs : Finset (ℝ×ℝ)) (level : ℝ) (hbase : ∀ x, eval ![x,level] F=0)
    (hgraphs : ∀ s∈graphs, ∀ y : ℝ, eval ![s.1*y+s.2,y] F=0) :
    graphs.card + 1 ≤ F.totalDegree := by
  classical
  let P := finSuccEquiv ℝ 1 F
  have hP : P ≠ 0 := fun h => hF ((finSuccEquiv ℝ 1).injective
    (h.trans (map_zero (finSuccEquiv ℝ 1)).symm))
  let enc := fun s : ℝ×ℝ => (C s.1 * X (0:Fin 1) + C s.2 : MvPolynomial (Fin 1) ℝ)
  have hinj : Function.Injective enc := by
    intro a b he
    have h0 := congrArg (eval (fun _ : Fin 1 => (0:ℝ))) he
    have h1 := congrArg (eval (fun _ : Fin 1 => (1:ℝ))) he
    simp [enc] at h0 h1
    exact Prod.ext (by linarith) h0
  have hsub : graphs.image enc ⊆ P.roots.toFinset := by
    rintro _ hs
    obtain ⟨s,hsg,rfl⟩ := mem_image.mp hs
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hP).mpr
    apply MvPolynomial.funext
    intro y
    change eval y (P.eval (enc s)) = eval y 0
    rw [map_zero,show eval y (P.eval (enc s)) = _ from
      eval_polynomial_eval_finSuccEquiv (x := y) F (enc s)]
    have hvec : (fun i => Fin.cases (eval y (enc s)) y i) = ![s.1*y 0+s.2,y 0] := by
      funext i
      fin_cases i
      · simp [enc]
      · rfl
    rw [hvec]
    exact hgraphs s hsg (y 0)
  have hroots : graphs.card ≤ P.natDegree := calc
    _ = (graphs.image enc).card := (card_image_of_injective _ hinj).symm
    _ ≤ P.roots.toFinset.card := card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
  let e := eval (fun _ : Fin 1 => level)
  have hpoly : P.map e = 0 := by
    apply Polynomial.funext
    intro x
    rw [Polynomial.eval_zero]
    exact (specialize F x level).trans (hbase x)
  have hlead := congrArg (fun R : Polynomial ℝ => R.coeff P.natDegree) hpoly
  change (P.map e).coeff P.natDegree = (0:Polynomial ℝ).coeff P.natDegree at hlead
  rw [Polynomial.coeff_map,Polynomial.coeff_zero] at hlead
  have hne : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hpos : 0 < (P.coeff P.natDegree).totalDegree := by
    by_contra! hz
    have hC := (totalDegree_eq_zero_iff_eq_C (p := P.coeff P.natDegree)).mp (Nat.eq_zero_of_le_zero hz)
    rw [hC] at hlead
    change (eval (fun _ : Fin 1 => level)) (C _) = 0 at hlead
    rw [eval_C] at hlead
    exact hne (hC.trans ((congrArg (MvPolynomial.C (σ := Fin 1)) hlead).trans (map_zero _)))
  have hdeg := totalDegree_coeff_finSuccEquiv_add_le F P.natDegree hne
  change (P.coeff P.natDegree).totalDegree + P.natDegree ≤ F.totalDegree at hdeg
  omega

/-- D distinct rays through the origin plus the baseline y=1 force a
polynomial of total degree at most D to vanish identically. -/
theorem zero_of_baseline_and_rays (F : MvPolynomial (Fin 2) ℝ) (slopes : Finset ℝ)
    (hd : F.totalDegree ≤ slopes.card)
    (hbase : ∀ x : ℝ, eval ![x,1] F=0)
    (hray : ∀ t∈slopes, ∀ y : ℝ, eval ![t*y,y] F=0) : F=0 := by
  classical
  by_contra hF
  let enc := fun t : ℝ => (t,(0:ℝ))
  have h := graph_lines_with_baseline F hF (slopes.image enc) 1 hbase (by
    intro s hs y
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    simpa [enc] using hray t ht y)
  rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)] at h
  omega

/-- info: 'PlaneLines.affine_line_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affine_line_count

/-- info: 'PlaneLines.bad_pair_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bad_pair_budget

/-- info: 'PlaneLines.graph_lines_with_baseline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms graph_lines_with_baseline

/-- info: 'PlaneLines.zero_of_baseline_and_rays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zero_of_baseline_and_rays

end
end PlaneLines
