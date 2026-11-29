import Mathlib

/-! Finite packing for a family of rich supports with bounded pairwise intersection.
The point and support-index types are arbitrary. -/
namespace ConicPacking
open Finset
open scoped Classical
noncomputable section
variable {α ι : Type*}

/-- A Cauchy–Schwarz packing bound. Even the total size of the sets is at most 2n,
so variable set sizes do not require truncation to t. -/
theorem packing (U : Finset α) (C : Finset ι) (F : ι → Finset α) (k t : ℕ)
    (hU : ∀ i ∈ C, F i ⊆ U) (ht : ∀ i ∈ C, t ≤ (F i).card)
    (hpair : ∀ i ∈ C, ∀ j ∈ C, i≠j → (F i ∩ F j).card ≤ k)
    (hgap : 2*k*U.card ≤ t^2) :
    C.card*t ≤ ∑ i ∈ C, (F i).card ∧ (∑ i ∈ C, (F i).card) ≤ 2*U.card := by
  let D (x : α) := C.filter fun i => x∈F i
  let I := ∑ i ∈ C, (F i).card
  have htotal : (∑ x ∈ U, (D x).card) = I := calc
    _ = ∑ i ∈ C, (U.filter (fun x => x∈F i)).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun x i => x∈F i)
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      congr 1
      ext x
      exact mem_filter.trans ⟨And.right,fun h => ⟨hU i hi h,h⟩⟩
  let both (x : α) (p : ι × ι) := x∈F p.1 ∧ x∈F p.2
  have hrow (x : α) : (D x).card^2 = ((C ×ˢ C).bipartiteAbove both x).card := by
    rw [sq,←card_product]
    congr 1
    ext ⟨i,j⟩
    simp only [D,both,mem_product,mem_filter,mem_bipartiteAbove]
    tauto
  have hcol (i j : ι) : (U.bipartiteBelow both (i,j)).card ≤ (F i ∩ F j).card := by
    apply card_le_card
    intro x hx
    exact mem_inter.mpr (mem_filter.mp hx).2
  have hdiag (i : ι) (hi : i∈C) :
      (∑ j ∈ C, (F i ∩ F j).card) ≤ (F i).card + (C.card-1)*k := by
    rw [←sum_erase_add _ _ hi,inter_self]
    have hsum : (∑ j ∈ C.erase i, (F i ∩ F j).card) ≤ ∑ _j ∈ C.erase i, k :=
      sum_le_sum fun j hj => hpair i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm
    simp only [sum_const,card_erase_of_mem hi,smul_eq_mul] at hsum
    omega
  have hsecond : (∑ x ∈ U, (D x).card^2) ≤ I + C.card*((C.card-1)*k) := calc
    _ = ∑ x ∈ U, ((C ×ˢ C).bipartiteAbove both x).card := sum_congr rfl fun x _ => hrow x
    _ = ∑ p ∈ C ×ˢ C, (U.bipartiteBelow both p).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow both
    _ ≤ ∑ p ∈ C ×ˢ C, (F p.1 ∩ F p.2).card := sum_le_sum fun p _ => hcol p.1 p.2
    _ = ∑ i ∈ C, ∑ j ∈ C, (F i ∩ F j).card := sum_product ..
    _ ≤ ∑ i ∈ C, ((F i).card + (C.card-1)*k) := sum_le_sum hdiag
    _ = _ := by simp [I,sum_add_distrib]
  have hl : C.card*t ≤ I := calc
    _ = ∑ _i ∈ C, t := by simp
    _ ≤ _ := sum_le_sum ht
  refine ⟨hl,?_⟩
  change I ≤ 2*U.card
  have hcs : I^2 ≤ U.card*(I+C.card*((C.card-1)*k)) := calc
    _ = (∑ x ∈ U, (D x).card)^2 := congrArg (fun a : ℕ => a^2) htotal.symm
    _ ≤ U.card * ∑ x ∈ U, (D x).card^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := Nat.mul_le_mul_left _ hsecond
  have hpaid : 2*(U.card*(C.card*((C.card-1)*k))) ≤ I^2 := calc
    _ ≤ (2*k*U.card)*C.card^2 := by
      calc
        _ = (2*U.card*C.card*k)*(C.card-1) := by ring
        _ ≤ (2*U.card*C.card*k)*C.card := Nat.mul_le_mul_left _ (Nat.sub_le ..)
        _ = _ := by ring
    _ ≤ t^2*C.card^2 := Nat.mul_le_mul_right _ hgap
    _ = (C.card*t)^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left hl 2
  by_cases hz : I=0
  · simp [hz]
  apply le_of_mul_le_mul_right (a:=I) _ (Nat.pos_of_ne_zero hz)
  nlinarith only [hcs,hpaid]

/-- Each point with two different supporting indices is counted by both orders of at least
one index pair. This gains a factor of two over the ordered-pair union bound. -/
theorem exceptions (P : Finset α) (C : Finset ι) (F : ι → Finset α) (k : ℕ)
    (hpair : ∀ i ∈ C, ∀ j ∈ C, i≠j → (F i ∩ F j).card ≤ k)
    (hw : ∀ x ∈ P, ∃ i ∈ C, ∃ j ∈ C, i≠j ∧ x∈F i ∧ x∈F j) :
    2*P.card ≤ k*(C.card*(C.card-1)) := by
  let both (x : α) (p : ι × ι) := x∈F p.1 ∧ x∈F p.2
  have hrow (x : α) (hx : x∈P) : 2 ≤ (C.offDiag.bipartiteAbove both x).card := by
    obtain ⟨i,hi,j,hj,hij,hx₁,hx₂⟩ := hw x hx
    apply one_lt_card.mpr
    refine ⟨(i,j),mem_filter.mpr ⟨mem_offDiag.mpr ⟨hi,hj,hij⟩,hx₁,hx₂⟩,
      (j,i),mem_filter.mpr ⟨mem_offDiag.mpr ⟨hj,hi,hij.symm⟩,hx₂,hx₁⟩,?_⟩
    exact fun h => hij (congrArg Prod.fst h)
  calc
    _ = ∑ _x ∈ P, 2 := by simp [mul_comm]
    _ ≤ ∑ x ∈ P, (C.offDiag.bipartiteAbove both x).card := sum_le_sum hrow
    _ = ∑ p ∈ C.offDiag, (P.bipartiteBelow both p).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow both
    _ ≤ ∑ _p ∈ C.offDiag, k := by
      apply sum_le_sum
      rintro ⟨i,j⟩ hp
      obtain ⟨hi,hj,hij⟩ := mem_offDiag.mp hp
      apply (card_le_card (t:=(F i ∩ F j)) ?_).trans (hpair i hi j hj hij)
      intro x hx
      exact mem_inter.mpr (mem_filter.mp hx).2
    _ = _ := by simp [Nat.mul_sub,mul_comm]

/-- For intersections of size at most four, 8n ≤ t² gives both mt ≤ 2n and
at most 8n²/t² exceptional centers. The inequalities include empty families. -/
theorem four_intersections (U P : Finset α) (C : Finset ι) (F : ι → Finset α) (t : ℕ)
    (hU : ∀ i ∈ C, F i ⊆ U) (ht : ∀ i ∈ C, t ≤ (F i).card)
    (hpair : ∀ i ∈ C, ∀ j ∈ C, i≠j → (F i ∩ F j).card ≤ 4)
    (hw : ∀ x ∈ P, ∃ i ∈ C, ∃ j ∈ C, i≠j ∧ x∈F i ∧ x∈F j)
    (hgap : 8*U.card ≤ t^2) :
    C.card*t ≤ 2*U.card ∧ 2*P.card ≤ 4*(C.card*(C.card-1)) ∧ P.card*t^2 ≤ 8*U.card^2 := by
  obtain ⟨h₁,h₂⟩ := packing U C F 4 t hU ht hpair hgap
  have h := h₁.trans h₂
  have hp := exceptions P C F 4 hpair hw
  refine ⟨h,hp,?_⟩
  have hweak : 2*P.card ≤ 4*C.card^2 := hp.trans (by
    rw [sq]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le ..)))
  have hcomb : 2*(P.card*t^2) ≤ 4*(2*U.card)^2 := calc
    _ = (2*P.card)*t^2 := (Nat.mul_assoc ..).symm
    _ ≤ (4*C.card^2)*t^2 := Nat.mul_le_mul_right _ hweak
    _ = 4*(C.card*t)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
  nlinarith only [hcomb]

/-- Summing the inverse-square threshold bound. A contribution at or below T may be
arbitrary, and there is no a priori maximum score assumption. -/
theorem sum_scores (U : Finset α) (score : α → ℕ) (T : ℕ) (hT : 0 < T)
    (htail : ∀ t : ℕ, T < t →
      (U.filter (fun x => t ≤ score x)).card*t^2 ≤ U.card*T^2) :
    (∑ x ∈ U, score x) ≤ 2*U.card*T := by
  let tail (i : ℕ) := (U.filter fun x => T+i+1 ≤ score x).card
  let W : ℝ := U.card*(T:ℝ)^2
  have ht : (0:ℝ)<T := by exact_mod_cast hT
  have step (i : ℕ) :
      (tail i : ℝ) + W/(T+i+1) ≤ W/(T+i) := by
    let z : ℝ := T+i
    have hz : 0<z := by dsimp [z]; positivity
    have hzp : 0<z+1 := by positivity
    have hraw : (tail i:ℝ)*(z+1)^2 ≤ W := by
      dsimp only [tail,z,W]
      exact_mod_cast htail (T+i+1) (by omega)
    have hsmall : (tail i:ℝ)*(z*(z+1)) ≤ W := by
      apply (mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)).trans hraw
      nlinarith
    change (tail i:ℝ)+ W/(z+1) ≤ W/z
    apply (le_div_iff₀ hz).mpr
    calc
      _ = ((tail i:ℝ)*(z*(z+1))+W*z)/(z+1) := by field_simp
      _ ≤ (W+W*z)/(z+1) := by gcongr
      _ = W := by field_simp; ring
  have hpartial (M : ℕ) : (∑ i ∈ range M, (tail i:ℝ)) + W/(T+M) ≤ U.card*(T:ℝ) := by
    induction M with
    | zero =>
      simp only [range_zero,sum_empty,Nat.cast_zero,add_zero,zero_add,W]
      apply (div_le_iff₀ ht).mpr
      rw [sq,mul_assoc]
    | succ M ih =>
      rw [sum_range_succ,Nat.cast_succ,←add_assoc (T:ℝ) (M:ℝ) 1]
      linarith [step M]
  let M := ∑ x ∈ U, score x
  have count (x : α) (hx : x∈U) :
      ((range M).filter fun i => T+i+1 ≤ score x).card = score x-T := by
    have hxM : score x ≤ M := single_le_sum (f:=score) (fun _ _ => Nat.zero_le _) hx
    have he : (range M).filter (fun i => T+i+1 ≤ score x) = range (score x-T) := by
      ext i
      simp only [mem_filter,mem_range]
      omega
    rw [he,card_range]
  have hsplit : M ≤ U.card*T + ∑ i ∈ range M, tail i := calc
    _ ≤ ∑ x ∈ U, (T+((range M).filter fun i => T+i+1 ≤ score x).card) := by
      apply sum_le_sum
      intro x hx
      rw [count x hx]
      omega
    _ = _ := by
      rw [sum_add_distrib]
      simp only [sum_const,nsmul_eq_mul]
      congr 1
      exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun x i => T+i+1 ≤ score x)
  have htel : (∑ i ∈ range M, (tail i:ℝ)) ≤ U.card*(T:ℝ) :=
    (le_add_of_nonneg_right (show 0≤W/(T+M) by dsimp [W]; positivity)).trans (hpartial M)
  have hnat : (∑ i ∈ range M, tail i) ≤ U.card*T := by exact_mod_cast htel
  calc
    _ ≤ U.card*T + U.card*T := hsplit.trans (Nat.add_le_add_left hnat _)
    _ = _ := by ring

/-- Aggregate version for a score such as the maximum match count at each center.
The support family may change at each threshold. -/
theorem sum_four_intersections (U : Finset α) (score : α → ℕ) (T : ℕ) (hT : 0 < T)
    (hgap : 8*U.card ≤ T^2)
    (cert : ∀ t : ℕ, T < t → ∃ (C : Finset ι) (F : ι → Finset α),
      (∀ i ∈ C, F i ⊆ U) ∧ (∀ i ∈ C, t ≤ (F i).card) ∧
      (∀ i ∈ C, ∀ j ∈ C, i≠j → (F i ∩ F j).card ≤ 4) ∧
      ∀ x ∈ U, t ≤ score x → ∃ i ∈ C, ∃ j ∈ C, i≠j ∧ x∈F i ∧ x∈F j) :
    (∑ x ∈ U, score x) ≤ 2*U.card*T := by
  apply sum_scores U score T hT
  intro t ht
  obtain ⟨C,F,hU,hsize,hpair,hw⟩ := cert t ht
  let P := U.filter (fun x => t ≤ score x)
  have h := four_intersections U P C F t hU hsize hpair
    (fun x hx => hw x (mem_filter.mp hx).1 (mem_filter.mp hx).2)
    (hgap.trans (Nat.pow_le_pow_left ht.le 2))
  calc
    _ ≤ 8*U.card^2 := h.2.2
    _ = U.card*(8*U.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hgap

/-- info: 'ConicPacking.four_intersections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms four_intersections

/-- info: 'ConicPacking.sum_scores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_scores

/-- info: 'ConicPacking.sum_four_intersections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_four_intersections

end
end ConicPacking
