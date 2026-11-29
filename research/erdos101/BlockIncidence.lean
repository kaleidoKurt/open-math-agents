import Mathlib

/-! Incidences with bounded pair codegrees outside a bounded-degree conflict relation. -/
namespace BlockIncidence
open Finset
open scoped Classical
noncomputable section
variable {ι ρ κ : Type*}

/-- Rows with one or more incidences in the block. -/
def active (R : Finset ρ) (C : Finset κ) (e : ρ → κ → Prop) : Finset ρ :=
  R.filter fun r => (C.filter (e r)).card ≠ 0

/-- The actual row-column incidence count in one block. -/
def incidences (R : Finset ρ) (C : Finset κ) (e : ρ → κ → Prop) : ℕ :=
  ∑ r ∈ R, (C.filter (e r)).card

/-- In one block, the sum of squared row degrees after subtracting the conflict
allowance is bounded by t times the number of nonconflicting ordered column pairs. -/
theorem excess_square (R : Finset ρ) (C : Finset κ) (e : ρ → κ → Prop)
    (bad : κ → κ → Prop) (w t : ℕ)
    (hbad : ∀ c ∈ C, (C.filter (bad c)).card ≤ w)
    (hcodeg : ∀ c ∈ C, ∀ d ∈ C, ¬bad c d → (R.filter (fun r => e r c ∧ e r d)).card ≤ t) :
    ∑ r ∈ R, ((C.filter (e r)).card-w)^2 ≤
      ((C ×ˢ C).filter (fun p => ¬bad p.1 p.2)).card * t := by
  let G := (C ×ˢ C).filter (fun p => ¬bad p.1 p.2)
  let rel (r : ρ) (p : κ × κ) := e r p.1 ∧ e r p.2
  have hrow (r : ρ) : ((C.filter (e r)).card-w)^2 ≤ (G.bipartiteAbove rel r).card := by
    let F := C.filter (e r)
    have hG : G.bipartiteAbove rel r = (F ×ˢ F).filter (fun p => ¬bad p.1 p.2) := by
      ext ⟨c,d⟩
      simp only [mem_bipartiteAbove,G,F,rel,mem_filter,mem_product]
      tauto
    have hlocal c (hc : c ∈ F) : F.card-w ≤ (F.filter (fun d => ¬bad c d)).card := by
      have hb := (card_le_card (filter_subset_filter (bad c) (show F ⊆ C from filter_subset ..))).trans
        (hbad c (mem_filter.mp hc).1)
      have he := card_filter_add_card_filter_not (s := F) (bad c)
      omega
    change (F.card-w)^2 ≤ _
    rw [hG]
    calc
      _ ≤ F.card*(F.card-w) := by rw [sq]; exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
      _ = ∑ _ ∈ F, (F.card-w) := by simp
      _ ≤ ∑ c ∈ F, (F.filter (fun d => ¬bad c d)).card := sum_le_sum hlocal
      _ = _ := by simp only [card_filter,sum_product]
  calc
    _ ≤ ∑ r ∈ R, (G.bipartiteAbove rel r).card := sum_le_sum (fun r _ => hrow r)
    _ = ∑ p ∈ G, (R.bipartiteBelow rel p).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow rel
    _ ≤ ∑ _ ∈ G, t := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hC,hfree⟩ := mem_filter.mp hp
      exact hcodeg _ (mem_product.mp hC).1 _ (mem_product.mp hC).2 hfree
    _ = _ := by simp [G]

/-- A block-dependent integer bound. The total excess is squared after
subtracting the sum of the local conflict allowances, one per active row.
Conflict symmetry and reflexivity are unnecessary. -/
theorem weighted (B : Finset ι) (R : ι → Finset ρ) (C : ι → Finset κ)
    (e : ι → ρ → κ → Prop) (bad : ι → κ → κ → Prop) (w t : ι → ℕ)
    (hbad : ∀ j ∈ B, ∀ c ∈ C j, ((C j).filter (bad j c)).card ≤ w j)
    (hcodeg : ∀ j ∈ B, ∀ c ∈ C j, ∀ d ∈ C j, ¬bad j c d →
      ((R j).filter (fun r => e j r c ∧ e j r d)).card ≤ t j) :
    ((∑ j ∈ B, incidences (R j) (C j) (e j)) -
      ∑ j ∈ B, w j * (active (R j) (C j) (e j)).card)^2 ≤
    (∑ j ∈ B, (active (R j) (C j) (e j)).card) *
      ∑ j ∈ B, (((C j) ×ˢ (C j)).filter fun p => ¬bad j p.1 p.2).card * t j := by
  let A j := active (R j) (C j) (e j)
  let K := B.sigma A
  let d (x : Σ _ : ι, ρ) := ((C x.1).filter (e x.1 x.2)).card
  let g (x : Σ _ : ι, ρ) := d x - w x.1
  have hI : ∑ j ∈ B, incidences (R j) (C j) (e j) = ∑ x ∈ K, d x := by
    rw [sum_sigma]
    apply sum_congr rfl
    intro j _
    change (∑ r ∈ R j, ((C j).filter (e j r)).card) = ∑ r ∈ A j, ((C j).filter (e j r)).card
    exact (sum_filter_ne_zero _).symm
  have hW : ∑ j ∈ B, w j*(A j).card = ∑ x ∈ K, w x.1 := by
    rw [sum_sigma]
    simp [mul_comm]
  have hsub : (∑ x ∈ K, d x) - (∑ x ∈ K, w x.1) ≤ ∑ x ∈ K, g x := by
    apply Nat.sub_le_of_le_add
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x _
    dsimp [g]
    omega
  have hE : (∑ x ∈ K, (g x)^2) ≤
      ∑ j ∈ B, (((C j) ×ˢ (C j)).filter fun p => ¬bad j p.1 p.2).card * t j := by
    rw [sum_sigma]
    apply sum_le_sum
    intro j hj
    apply excess_square (A j) (C j) (e j) (bad j) (w j) (t j) (hbad j hj)
    intro c hc k hk hfree
    exact (card_le_card (filter_subset_filter _ (show A j ⊆ R j from filter_subset ..))).trans
      (hcodeg j hj c hc k hk hfree)
  have hS : K.card = ∑ j ∈ B, (A j).card := card_sigma .. 
  change ((∑ j ∈ B, incidences (R j) (C j) (e j)) - ∑ j ∈ B, w j*(A j).card)^2 ≤
    (∑ j ∈ B, (A j).card) * _
  rw [hI,hW,←hS]
  exact (Nat.pow_le_pow_left hsub 2).trans (sq_sum_le_card_mul_sum_sq.trans (Nat.mul_le_mul_left _ hE))

private theorem sqrt_bound (I w S t M J : ℕ) (h : (I-w*S)^2 ≤ S*(J*(M^2*t))) :
    (I : ℝ) ≤ Real.sqrt t * M * Real.sqrt ((J : ℝ)*S) + w*S := by
  have hs : (((I-w*S : ℕ) : ℝ))^2 ≤ (S : ℝ)*(J*(M^2*t)) := by
    exact_mod_cast h
  have hsqrt : (Real.sqrt t*M*Real.sqrt ((J : ℝ)*S))^2 = (S : ℝ)*(J*(M^2*t)) := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg t),Real.sq_sqrt (by positivity)]
    ring
  have hex : ((I-w*S : ℕ) : ℝ) ≤ Real.sqrt t*M*Real.sqrt ((J : ℝ)*S) :=
    (sq_le_sq₀ (Nat.cast_nonneg (α := ℝ) (I-w*S)) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg M)) (Real.sqrt_nonneg _))).mp (hs.trans_eq hsqrt.symm)
  have hI : (I : ℝ) ≤ ((I-w*S : ℕ) : ℝ) + (w : ℝ)*S := by
    exact_mod_cast (show I ≤ I-w*S+w*S by omega)
  linarith

/-- With uniform t,w, at most J blocks, and at most M columns per block,
I ≤ sqrt(t) M sqrt(J S) + w S. S counts only row-block pairs actually hit. -/
theorem uniform (B : Finset ι) (R : ι → Finset ρ) (C : ι → Finset κ)
    (e : ι → ρ → κ → Prop) (bad : ι → κ → κ → Prop) (w t M J : ℕ)
    (hJ : B.card ≤ J) (hM : ∀ j ∈ B, (C j).card ≤ M)
    (hbad : ∀ j ∈ B, ∀ c ∈ C j, ((C j).filter (bad j c)).card ≤ w)
    (hcodeg : ∀ j ∈ B, ∀ c ∈ C j, ∀ d ∈ C j, ¬bad j c d →
      ((R j).filter (fun r => e j r c ∧ e j r d)).card ≤ t) :
    let S := ∑ j ∈ B, (active (R j) (C j) (e j)).card
    let I := ∑ j ∈ B, incidences (R j) (C j) (e j)
    (I : ℝ) ≤ Real.sqrt t * M * Real.sqrt ((J : ℝ)*S) + w*S := by
  intro S I
  have h := weighted B R C e bad (fun _ => w) (fun _ => t) hbad hcodeg
  rw [← mul_sum] at h
  change (I-w*S)^2 ≤ S * _ at h
  have hsum : (∑ j ∈ B, (((C j) ×ˢ (C j)).filter fun p => ¬bad j p.1 p.2).card * t) ≤
      J*(M^2*t) := calc
    _ ≤ ∑ _ ∈ B, M^2*t := by
      apply sum_le_sum
      intro j hj
      apply Nat.mul_le_mul_right
      calc
        _ ≤ ((C j) ×ˢ (C j)).card := card_filter_le ..
        _ = (C j).card^2 := by rw [card_product,sq]
        _ ≤ M^2 := Nat.pow_le_pow_left (hM j hj) _
    _ = B.card*(M^2*t) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hJ
  exact sqrt_bound I w S t M J (h.trans (Nat.mul_le_mul_left _ hsum))

/-- info: 'BlockIncidence.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms uniform

/-- Numerical specialization at α=2/5 and partition scale comparable to n^(1/4).
The constant K includes the comparability factor for the partition scale.
The two exponents are 2.95625 and 2.5125. -/
theorem quarter_scale {I n K S J t M w : ℝ} (hn : 0 < n) (hK : 0 ≤ K)
    (hS : 0 ≤ S) (hJ : 0 ≤ J) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (hinc : I ≤ Real.sqrt t*M*Real.sqrt (J*S)+w*S)
    (ht' : t ≤ K*n^(2/5 : ℝ)) (hM' : M ≤ K*n) (hJ' : J ≤ n)
    (hS' : S ≤ K*n^(201/80 : ℝ)) (hw : w ≤ K) :
    I ≤ K^2*n^(473/160 : ℝ) + K^2*n^(201/80 : ℝ) := by
  have he : n^(2/5 : ℝ) * n^(3 : ℝ) * n^(201/80 : ℝ) = (n^(473/160 : ℝ))^2 := by
    rw [← Real.rpow_add hn,← Real.rpow_add hn,← Real.rpow_mul_natCast hn.le]
    norm_num
  have hs : (Real.sqrt t*M*Real.sqrt (J*S))^2 ≤ (K^2*n^(473/160 : ℝ))^2 := calc
    _ = t*M^2*(J*S) := by rw [mul_pow,mul_pow,Real.sq_sqrt ht,Real.sq_sqrt (mul_nonneg hJ hS)]
    _ ≤ (K*n^(2/5 : ℝ))*(K*n)^2*(n*(K*n^(201/80 : ℝ))) := by gcongr
    _ = K^4 * (n^(2/5 : ℝ)*n^(3 : ℝ)*n^(201/80 : ℝ)) := by
      rw [show n^(3 : ℝ) = n^3 by exact_mod_cast Real.rpow_natCast n 3]
      ring
    _ = _ := by rw [he]; ring
  have ha := (sq_le_sq₀ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hM) (Real.sqrt_nonneg _))
    (mul_nonneg (sq_nonneg K) (Real.rpow_nonneg hn.le _))).mp hs
  have hb : w*S ≤ K^2*n^(201/80 : ℝ) := calc
    _ ≤ K*(K*n^(201/80 : ℝ)) := mul_le_mul hw hS' hS hK
    _ = _ := by ring
  exact hinc.trans (add_le_add ha hb)

/-- info: 'BlockIncidence.quarter_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms quarter_scale

end
end BlockIncidence
