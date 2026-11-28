import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1

/-! A separated copy of an extremal set preserves all the original points.
Iterating two copies in intervals of triple length supplies the dense cutoff.
Credit: @kaleidoKurt. -/

namespace OMA.Erdos142Amplification

open Filter Erdos142

/-- Two four-free sets can be placed in separate intervals without introducing a
four-term progression. This lets the set that forces many colors differ from
the set that realizes the maximum density. -/
theorem separated_four_free {N b : ℕ} {X Y : Finset ℕ} (gap : 2*N ≤ b)
    (hX : X ⊆ Finset.Icc 1 N) (hY : Y ⊆ Finset.Icc 1 N)
    (fX : (X : Set ℕ).IsAPOfLengthFree 4) (fY : (Y : Set ℕ).IsAPOfLengthFree 4) :
    ((X ∪ Y.image (fun y => b+y) : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4 := by
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (k := 4) (by decide)
  rintro ⟨a, d, hd, h⟩
  have lanes (i : ℕ) (hi : i < 4) :
      a+i*d ≤ N ∨ (b < a+i*d ∧ a+i*d ≤ b+N) := by
    rcases Finset.mem_union.mp (h i hi) with hx | hy
    · exact Or.inl (Finset.mem_Icc.mp (hX hx)).2
    · obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hy
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hY hy)
      exact Or.inr ⟨by omega, by omega⟩
  have same : a+3*d ≤ N ∨ b < a := by
    have h0 := lanes 0 (by decide)
    have h1 := lanes 1 (by decide)
    have h2 := lanes 2 (by decide)
    have h3 := lanes 3 (by decide)
    omega
  rcases same with hlow | hhigh
  · apply OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step
        (k := 4) (by decide) fX ⟨a, d, hd, ?_⟩
    intro i hi
    rcases Finset.mem_union.mp (h i hi) with hx | hy
    · exact hx
    · obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hy
      have hypos := (Finset.mem_Icc.mp (hY hy)).1
      have hid := Nat.mul_le_mul_right d (show i ≤ 3 by omega)
      omega
  · apply OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step
        (k := 4) (by decide) fY ⟨a-b, d, hd, ?_⟩
    intro i hi
    rcases Finset.mem_union.mp (h i hi) with hx | hy
    · have hu := (Finset.mem_Icc.mp (hX hx)).2
      omega
    · obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hy
      have heq : a-b+i*d = y := by omega
      exact heq ▸ hy

/-- The two translated copies supply a direct ternary construction for the
eventual size assumption in the dense-cover question. -/
theorem extremal_threefold (N : ℕ) : 2*r 4 N ≤ r 4 (3*N) := by
  classical
  obtain ⟨Y, hY, fY, hcY⟩ :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2.extremizer (k := 4) (by decide) N
  let Z := Y.image (fun y => 2*N+y)
  have sep : Disjoint Y Z := by
    apply Finset.disjoint_left.mpr
    intro x hx hz
    obtain ⟨y, hym, he⟩ := Finset.mem_image.mp hz
    have hl := (Finset.mem_Icc.mp (hY hym)).1
    have hu := (Finset.mem_Icc.mp (hY hx)).2
    omega
  have inRange : Y ∪ Z ⊆ Finset.Icc 1 (3*N) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hz
    · obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hY hx)
      exact Finset.mem_Icc.mpr ⟨hl, by omega⟩
    · obtain ⟨y, hym, he⟩ := Finset.mem_image.mp hz
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hY hym)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hZ : Z.card = Y.card :=
    Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
  have bound := OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard inRange
    (separated_four_free (b := 2*N) le_rfl hY hY fY fY)
  change (Y ∪ Z).card ≤ r 4 (3*N) at bound
  rw [Finset.card_union_of_disjoint sep, hZ, hcY] at bound
  omega

theorem ternary_extremal (j : ℕ) : 2^j ≤ r 4 (3^j) := by
  induction j with
  | zero =>
    have free : (({1} : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4 := by
      apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (k := 4) (by decide)
      rintro ⟨a, d, hd, h⟩
      have h₀ := h 0 (by decide)
      have h₁ := h 1 (by decide)
      simp at h₀ h₁
      omega
    simpa using OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard
      (N := 1) (by simp : ({1} : Finset ℕ) ⊆ Finset.Icc 1 1) free
  | succ j ih =>
    simpa [pow_succ, Nat.mul_comm] using
      (Nat.mul_le_mul_left 2 ih).trans (extremal_threefold (3^j))

/-- Every interval beyond a fixed finite size has a four-free set with square
larger than four times the length. -/
theorem eventually_large_extremal : ∀ᶠ N : ℕ in atTop, 4*N < (r 4 N)^2 := by
  have scale (j : ℕ) (hj : 9 ≤ j) : 12*3^j < 4^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [pow_succ, pow_succ]
      omega
  filter_upwards [Filter.eventually_ge_atTop (3^9 : ℕ)] with N hN
  let j := Nat.log 3 N
  have hj : 9 ≤ j := Nat.le_log_of_pow_le (by decide) hN
  have hlow : 3^j ≤ N := Nat.pow_log_le_self 3 (by omega)
  have hhigh : N < 3^j*3 := by
    simpa [j, pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 3) N
  have bound : 2^j ≤ r 4 N := (ternary_extremal j).trans
    (OMA.R_Erdos142_erdos_142_variants_lower_R2.maxCard_monotone 4 hlow)
  have squared := Nat.pow_le_pow_left bound 2
  have hpow : (2^j : ℕ)^2 = 4^j := by
    rw [← Nat.pow_mul, Nat.mul_comm j 2, Nat.pow_mul]
  calc
    4*N < 12*3^j := by omega
    _ < 4^j := scale j hj
    _ = (2^j)^2 := hpow.symm
    _ ≤ (r 4 N)^2 := squared

/-- Adjoin a maximum-size four-free set to an arbitrary potential coloring
obstruction. The union preserves that obstruction, has at least the sum of
the two sizes, and satisfies the dense input condition. -/
theorem establish_amplification : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1.H1 := by
  classical
  filter_upwards [eventually_large_extremal] with L hlarge
  intro X hX fX
  obtain ⟨Y, hY, fY, hcY⟩ :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2.extremizer (k := 4) (by decide) L
  let T := Y.image (fun y => 3*L+y)
  have sep : Disjoint X T := by
    apply Finset.disjoint_left.mpr
    intro x hx ht
    obtain ⟨y, hym, he⟩ := Finset.mem_image.mp ht
    have hl := (Finset.mem_Icc.mp (hY hym)).1
    have hu := (Finset.mem_Icc.mp (hX hx)).2
    omega
  have ht : T.card = Y.card :=
    Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
  have hcard : (X ∪ T).card = X.card+r 4 L := by
    rw [Finset.card_union_of_disjoint sep, ht, hcY]
  refine ⟨X ∪ T, Finset.subset_union_left, ?_,
    separated_four_free (b := 3*L) (by omega) hX hY fX fY, by omega, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | ht
    · obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hX hx)
      exact Finset.mem_Icc.mpr ⟨hl, by omega⟩
    · obtain ⟨y, hym, he⟩ := Finset.mem_image.mp ht
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hY hym)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · exact hlarge.trans_le (Nat.pow_le_pow_left (by omega : r 4 L ≤ (X ∪ T).card) 2)

end OMA.Erdos142Amplification

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1.H1 :=
  OMA.Erdos142Amplification.establish_amplification
