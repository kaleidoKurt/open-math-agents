import Mathlib

/-! Finite deletion and group identities used in the incidence-label arguments. -/

namespace IncidenceLabels

/-- One selected block per forbidden cycle suffices to remove every cycle. -/
theorem delete_one_per_cycle {E I : Type*} [DecidableEq E]
    (blocks : Finset E) (cycles : Finset I) (support : I → Finset E)
    (pick : I → E) (hpick : ∀ i ∈ cycles, pick i ∈ support i) :
    ∃ good ⊆ blocks, blocks.card ≤ good.card + cycles.card ∧
      ∀ i ∈ cycles, ¬ support i ⊆ good := by
  let removed := cycles.image pick
  refine ⟨blocks \ removed, Finset.sdiff_subset, ?_, ?_⟩
  · calc
      blocks.card ≤ ((blocks \ removed) ∪ removed).card := by
        apply Finset.card_le_card
        intro e he
        by_cases hr : e ∈ removed
        · exact Finset.mem_union_right _ hr
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, hr⟩)
      _ ≤ (blocks \ removed).card + removed.card := Finset.card_union_le _ _
      _ ≤ (blocks \ removed).card + cycles.card := Nat.add_le_add_left Finset.card_image_le _
  · intro i hi sub
    have hmem := sub (hpick i hi)
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image_of_mem pick hi)

/-- The fourth generator can be removed after passing to a suitable quotient. -/
theorem drop_fourth {G K : Type*} [Group G] [Group K] (q : G →* K)
    {a b c d : G} (rel : a*b = c*d) (hd : q d = 1) :
    q a * q b = q c := by
  simpa only [map_mul, hd, mul_one] using congrArg q rel

/-- In the square presentation, equal diagonals at one third mark would
    force the corresponding fourth point labels to agree. -/
theorem same_diagonal {G : Type*} [Group G] {a b a' b' c d d' : G}
    (h : a*b = c*d) (h' : a'*b' = c*d') (heq : a*b = a'*b') : d = d' := by
  exact mul_left_cancel (h.symm.trans (heq.trans h'))

/-- Even if the three role maps differ, an injective third-role map of a
    complete multiplication table into an abelian group forces commutativity. -/
theorem full_table_commutes {G K : Type*} [Group G] [CommGroup K]
    (a b c : G → K) (inj : Function.Injective c)
    (rel : ∀ x y, a x * b y = c (x*y)) (x y : G) : x*y = y*x := by
  have norm (u v : G) : c (u*v) * c 1 = c u * c v := by
    have h0 : a 1 * b 1 = c 1 := by simpa using rel 1 1
    have hu : a u * b 1 = c u := by simpa using rel u 1
    have hv : a 1 * b v = c v := by simpa using rel 1 v
    rw [← rel, ← h0, ← hu, ← hv]
    ac_rfl
  apply inj
  apply mul_right_cancel (b := c 1)
  rw [norm, norm, mul_comm]

/-- The numerical gain in the random alteration after rescaling by n. -/
theorem alteration_gain {β s : ℝ} (hs : 0 ≤ s) (hcube : 12 * s^3 ≤ β) :
    3 / 4 * β * s ≤ β * s - 3 * s^4 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hcube) hs]

/-- A uniform four-word fixed point test only needs to separate a
    particular word from the identity, on the chosen common base frame. -/
theorem close_four_word {G X I : Type*} [Group G] [MulAction G X]
    (frame : I → X) (g p q k : G)
    (detect : (∀ i, (k⁻¹ * g * p⁻¹ * q) • frame i = frame i) →
      k⁻¹ * g * p⁻¹ * q = 1)
    (agree : ∀ i, g • (p⁻¹ • (q • frame i)) = k • frame i) :
    g * (p⁻¹ * q) = k := by
  have hword := detect (by
    intro i
    simpa only [mul_smul, inv_smul_smul] using
      congrArg (fun x : X => k⁻¹ • x) (agree i))
  calc
    g * (p⁻¹ * q) = k * (k⁻¹ * g * p⁻¹ * q) := by group
    _ = k := by rw [hword, mul_one]

/-- A point on two nonparallel lines over a subfield lies in that subfield
    in both coordinates. This bounds the lines that meet a field layer. -/
theorem intersection_in_subfield {F : Type*} [Field F] (K : Subfield F)
    {a b c d e f x y : F} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (hd : d ∈ K) (he : e ∈ K) (hf : f ∈ K) (hdet : a*e-b*d ≠ 0)
    (h₁ : a*x+b*y = c) (h₂ : d*x+e*y = f) : x ∈ K ∧ y ∈ K := by
  have hK := K.sub_mem (K.mul_mem ha he) (K.mul_mem hb hd)
  have hx : x = (c*e-b*f)/(a*e-b*d) := (eq_div_iff hdet).2 (by
    linear_combination e*h₁ - b*h₂)
  have hy : y = (a*f-c*d)/(a*e-b*d) := (eq_div_iff hdet).2 (by
    linear_combination a*h₂ - d*h₁)
  rw [hx, hy]
  exact ⟨K.div_mem (K.sub_mem (K.mul_mem hc he) (K.mul_mem hb hf)) hK,
    K.div_mem (K.sub_mem (K.mul_mem ha hf) (K.mul_mem hc hd)) hK⟩

end IncidenceLabels

#print axioms IncidenceLabels.delete_one_per_cycle
#print axioms IncidenceLabels.drop_fourth
#print axioms IncidenceLabels.same_diagonal
#print axioms IncidenceLabels.full_table_commutes
#print axioms IncidenceLabels.alteration_gain
#print axioms IncidenceLabels.close_four_word
#print axioms IncidenceLabels.intersection_in_subfield
