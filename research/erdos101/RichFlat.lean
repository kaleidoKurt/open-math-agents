import Mathlib

/-! A shared sample for dense rows of uniformly bounded local rank. -/

open Finset
open scoped Classical

namespace RichFlat

variable {α ι : Type*}

/-- If fewer than half the rows capture half the density, some sample point
belongs to the uncovered part of at least a quarter-density fraction of rows. -/
private theorem next_point
    (X : Finset α) (hX : X.Nonempty) (H : Finset ι) (B : ι → Finset α)
    (covered : ι → α → Prop) (γ : ℝ) (hγ : 0 < γ)
    (hB : ∀ v ∈ H, B v ⊆ X)
    (hdense : ∀ v ∈ H, γ * X.card ≤ (B v).card)
    (hfew : ¬ H.card ≤ 2 * (H.filter fun v =>
      γ * X.card / 2 ≤ ((B v).filter (covered v)).card).card) :
    ∃ x ∈ X, γ * H.card / 4 ≤
      ((H.filter fun v => x ∈ B v ∧ ¬ covered v x).card : ℝ) := by
  classical
  let G := H.filter fun v => γ * X.card / 2 ≤ ((B v).filter (covered v)).card
  let U := H \ G
  have hG : G ⊆ H := filter_subset ..
  have hpartition : U.card + G.card = H.card := card_sdiff_add_card_eq_card hG
  change ¬ H.card ≤ 2 * G.card at hfew
  have hhalf : (H.card : ℝ) ≤ 2 * U.card := by exact_mod_cast (show H.card ≤ 2*U.card by omega)
  let rel := fun (v : ι) (x : α) => x ∈ B v ∧ ¬ covered v x
  have hrow (v) (hv : v ∈ U) : γ * X.card / 2 ≤ ((X.bipartiteAbove rel v).card : ℝ) := by
    obtain ⟨hvH, hvG⟩ := mem_sdiff.mp hv
    have hfail : ¬ γ * X.card / 2 ≤ ((B v).filter (covered v)).card :=
      fun h => hvG (mem_filter.mpr ⟨hvH,h⟩)
    have hparts := (B v).card_filter_add_card_filter_not (covered v)
    have heq : X.bipartiteAbove rel v = (B v).filter (fun x => ¬ covered v x) := by
      ext x
      simp only [mem_bipartiteAbove, rel, mem_filter]
      exact ⟨And.right, fun h => ⟨hB v hvH h.1, h⟩⟩
    rw [heq]
    have hparts' : (((B v).filter (covered v)).card : ℝ) +
        ((B v).filter (fun x => ¬ covered v x)).card = (B v).card := by exact_mod_cast hparts
    linarith [hdense v hvH]
  by_contra! h
  have hcol (x) (hx : x ∈ X) : ((U.bipartiteBelow rel x).card : ℝ) < γ * H.card / 4 := by
    apply lt_of_le_of_lt _ (h x hx)
    exact_mod_cast card_le_card (show U.bipartiteBelow rel x ⊆ H.filter (fun v => rel v x) from
      fun v hv => mem_filter.mpr ⟨(mem_sdiff.mp ((mem_bipartiteBelow rel).mp hv).1).1,
        ((mem_bipartiteBelow rel).mp hv).2⟩)
  have hcount := card_nsmul_lt_card_nsmul_of_le_of_lt rel hX hrow hcol
  simp only [nsmul_eq_mul] at hcount
  nlinarith only [hcount, mul_le_mul_of_nonneg_right hhalf
    (show 0 ≤ γ * X.card from mul_nonneg hγ.le (Nat.cast_nonneg _))]

/-- A single sample of at most ⌈4d/γ⌉ points contains witnesses of size
at most d for at least half the rows. Each successful witness captures at
least γ|X|/2 members of its own row. Rank and closure may vary with the row. -/
theorem sample
    (X : Finset α) (hX : X.Nonempty) (H : Finset ι) (B : ι → Finset α)
    (cl : ι → Finset α → α → Prop) (rank : ι → Finset α → ℕ)
    (d : ℕ) (γ : ℝ) (hγ : 0 < γ)
    (hB : ∀ v ∈ H, B v ⊆ X)
    (hdense : ∀ v ∈ H, γ * X.card ≤ (B v).card)
    (hbound : ∀ v ∈ H, ∀ A ⊆ B v, rank v A ≤ d)
    (hrise : ∀ v ∈ H, ∀ A ⊆ B v, ∀ x ∈ B v, ¬cl v A x →
      rank v A < rank v (insert x A)) :
    ∃ S ⊆ X, S.card ≤ ⌈4*(d:ℝ)/γ⌉₊ ∧ ∃ W : ι → Finset α,
      (∀ v ∈ H, W v ⊆ S ∩ B v ∧ (W v).card ≤ d) ∧
      H.card ≤ 2 * (H.filter fun v =>
        γ * X.card / 2 ≤ ((B v).filter (cl v (W v))).card).card := by
  classical
  by_cases hH : H.Nonempty
  swap
  · simpa [not_nonempty_iff_eq_empty.mp hH] using
      (show ∃ S ⊆ X, S.card ≤ ⌈4*(d:ℝ)/γ⌉₊ from ⟨∅, empty_subset _, by simp⟩)
  let m := ⌈4*(d:ℝ)/γ⌉₊
  let g : ℝ := γ * H.card / 4
  have hHpos : (0:ℝ) < H.card := by exact_mod_cast hH.card_pos
  have hg : 0 < g := by dsimp [g]; positivity
  by_contra hnone
  have build (j : ℕ) (hj : j ≤ m+1) : ∃ S ⊆ X, S.card ≤ j ∧ ∃ W : ι → Finset α,
      (∀ v ∈ H, W v ⊆ S ∩ B v ∧ (W v).card ≤ rank v (W v)) ∧
      (j:ℝ)*g ≤ ∑ v ∈ H, (rank v (W v) : ℝ) := by
    induction j with
    | zero =>
      exact ⟨∅, empty_subset _, by simp, fun _ => ∅, by simp, by simp; positivity⟩
    | succ j ih =>
      have hjm : j ≤ m := by omega
      obtain ⟨S, hSX, hSj, W, hW, hpot⟩ := ih (by omega)
      have hWB (v) (hv : v∈H) : W v ⊆ B v := (hW v hv).1.trans inter_subset_right
      have hfew : ¬ H.card ≤ 2 * (H.filter fun v =>
          γ * X.card / 2 ≤ ((B v).filter (cl v (W v))).card).card := by
        intro h
        exact hnone ⟨S, hSX, hSj.trans hjm, W,
          fun v hv => ⟨(hW v hv).1, (hW v hv).2.trans (hbound v hv _ (hWB v hv))⟩, h⟩
      obtain ⟨x, hx, hxgain⟩ := next_point X hX H B (fun v => cl v (W v)) γ hγ hB hdense hfew
      let E := H.filter fun v => x ∈ B v ∧ ¬cl v (W v) x
      let W' := fun v => if v∈E then insert x (W v) else W v
      have hE : E ⊆ H := filter_subset ..
      have hinc (v) (hv : v∈E) : rank v (W v) < rank v (insert x (W v)) :=
        hrise v (hE hv) _ (hWB v (hE hv)) x (mem_filter.mp hv).2.1 (mem_filter.mp hv).2.2
      refine ⟨insert x S, insert_subset hx hSX, (card_insert_le ..).trans (by omega), W', ?_, ?_⟩
      · intro v hv
        have old : W v ⊆ insert x S ∩ B v :=
          (hW v hv).1.trans (inter_subset_inter (subset_insert ..) (by rfl))
        by_cases he : v∈E
        · simp only [W', if_pos he]
          exact ⟨insert_subset (mem_inter.mpr ⟨mem_insert_self .., (mem_filter.mp he).2.1⟩) old,
            (card_insert_le ..).trans ((Nat.succ_le_succ (hW v hv).2).trans (hinc v he))⟩
        · simpa [W', he] using And.intro old (hW v hv).2
      · change g ≤ (E.card : ℝ) at hxgain
        have hterm (v) (hv : v∈H) :
            rank v (W v) + (if v ∈ E then 1 else 0) ≤ rank v (W' v) := by
          by_cases he : v∈E
          · simpa [W', he] using hinc v he
          · simp [W', he]
        have hfilter : H.filter (fun v => v∈E) = E := by ext v; simp [and_iff_right_of_imp (hE ·)]
        have hind : (∑ v ∈ H, if v∈E then 1 else 0 : ℕ) = E.card := by
          simpa only [Finset.sum_boole, Nat.cast_id] using congrArg Finset.card hfilter
        have hsum := sum_le_sum hterm
        rw [sum_add_distrib, hind] at hsum
        have hsum' : (∑ v ∈ H, (rank v (W v) : ℝ)) + E.card ≤
            ∑ v ∈ H, (rank v (W' v) : ℝ) := by exact_mod_cast hsum
        push_cast
        linarith
  obtain ⟨S, _, _, W, hW, hpot⟩ := build (m+1) le_rfl
  have hcap : (∑ v ∈ H, (rank v (W v) : ℝ)) ≤ H.card*(d:ℝ) := by
    simpa using sum_le_sum (s := H) (g := fun _ => (d:ℝ)) (fun v hv => by
      exact_mod_cast hbound v hv _ ((hW v hv).1.trans inter_subset_right))
  have hm : 4*(d:ℝ) ≤ (m:ℝ)*γ := (div_le_iff₀ hγ).mp (Nat.le_ceil _)
  have hmg : H.card*(d:ℝ) ≤ (m:ℝ)*g := by
    dsimp [g]
    nlinarith only [mul_le_mul_of_nonneg_right hm hHpos.le]
  push_cast at hpot
  nlinarith only [hpot, hcap, hmg, hg]

/-- The geometric instance uses ordinary affine dimension D, so a witness
can require D+1 points. The ambient affine space can have infinite dimension. -/
theorem affine_sample
    {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    (X : Finset P) (hX : X.Nonempty) (H : Finset ι) (B : ι → Finset P)
    (D : ℕ) (γ : ℝ) (hγ : 0 < γ)
    (hB : ∀ v ∈ H, B v ⊆ X)
    (hdense : ∀ v ∈ H, γ * X.card ≤ (B v).card)
    (hdim : ∀ v ∈ H, Module.finrank ℝ (vectorSpan ℝ (B v : Set P)) ≤ D) :
    ∃ S ⊆ X, S.card ≤ ⌈4*((D+1:ℕ):ℝ)/γ⌉₊ ∧ ∃ W : ι → Finset P,
      (∀ v ∈ H, W v ⊆ S ∩ B v ∧ (W v).card ≤ D+1) ∧
      H.card ≤ 2 * (H.filter fun v =>
        γ * X.card / 2 ≤ ((B v).filter fun x => x ∈ affineSpan ℝ (W v : Set P)).card).card := by
  classical
  let rank := fun A : Finset P =>
    if A.Nonempty then Module.finrank ℝ (vectorSpan ℝ (A : Set P)) + 1 else 0
  apply sample X hX H B (fun _ A x => x ∈ affineSpan ℝ (A : Set P))
    (fun _ A => rank A) (D+1) γ hγ hB hdense
  · intro v hv A hA
    by_cases h : A.Nonempty
    · have := finiteDimensional_vectorSpan_of_finite ℝ (B v).finite_toSet
      simp only [rank, if_pos h]
      exact Nat.succ_le_succ ((Submodule.finrank_mono (vectorSpan_mono ℝ
        (show (A:Set P) ⊆ (B v : Set P) from hA))).trans (hdim v hv))
    · simp [rank, h]
  · intro v hv A hA x hx he
    have hi : (insert x A).Nonempty := ⟨x, mem_insert_self ..⟩
    by_cases h : A.Nonempty
    · have hlt : affineSpan ℝ (A : Set P) < affineSpan ℝ (↑(insert x A) : Set P) :=
        lt_of_le_of_ne (affineSpan_mono ℝ (show (A:Set P) ⊆ ↑(insert x A) from subset_insert ..))
          (fun hEq => he (hEq.symm ▸ (subset_affineSpan ℝ _ (show x ∈ (insert x A : Finset P)
            from mem_insert_self ..))))
      have hdir := AffineSubspace.direction_lt_of_nonempty hlt (h.to_set.affineSpan ℝ)
      rw [direction_affineSpan, direction_affineSpan] at hdir
      have := finiteDimensional_vectorSpan_of_finite ℝ (insert x A).finite_toSet
      simpa only [rank, if_pos h, if_pos hi, Nat.add_lt_add_iff_right] using
        Submodule.finrank_lt_finrank_of_lt hdir
    · simp [rank, h, hi]

/-- info: 'RichFlat.sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sample

/-- info: 'RichFlat.affine_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affine_sample

end RichFlat
