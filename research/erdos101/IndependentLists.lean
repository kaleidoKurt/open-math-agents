import Mathlib

/-! Integer double counting for independent lists sampled with replacement in each coordinate.
Each list is used jointly for both candidates in a collision. -/
namespace IndependentLists
open Finset
open scoped Classical
noncomputable section
variable {α β Ω : Type*}

def collisions (P : Finset α) (f : α → β) :=
  (P ×ˢ P).filter fun e => e.1 ≠ e.2 ∧ f e.1 = f e.2

theorem collision_spec {P : Finset α} {f : α → β} {e : α × α} (he : e ∈ collisions P f) :
    e.1 ≠ e.2 ∧ f e.1 = f e.2 := (mem_filter.mp he).2

private theorem defect (P : Finset α) (f : α → β) :
    P.card ≤ (P.image f).card + (collisions P f).card := by
  let I := P.image f
  have rep (i : I) : ∃ p ∈ P, f p = i := mem_image.mp i.2
  choose r hr hf using rep
  let l (p : P) : I := ⟨f p,mem_image_of_mem _ p.2⟩
  let g (p : P) : I ⊕ (collisions P f) :=
    if h : (p:α) = r (l p) then .inl (l p) else
    .inr ⟨(p,r (l p)),mem_filter.mpr ⟨mem_product.mpr ⟨p.2,hr _⟩,h,(hf (l p)).symm⟩⟩
  have hinj : Function.Injective g := by
    intro p q he
    by_cases hp : (p:α)=r (l p) <;> by_cases hq : (q:α)=r (l q)
    · simp only [g,dif_pos hp,dif_pos hq,Sum.inl.injEq] at he
      exact Subtype.ext (hp.trans ((congrArg r he).trans hq.symm))
    · simp [g,hp,hq] at he
    · simp [g,hp,hq] at he
    · simp only [g,dif_neg hp,dif_neg hq,Sum.inr.injEq] at he
      exact Subtype.ext (congrArg (fun e : collisions P f => e.1.1) he)
  simpa [I] using Fintype.card_le_of_injective g hinj

private theorem incidence_sum [DecidableEq Ω] (P : Finset α) (U : Finset Ω) (W : α → Finset Ω)
    (hW : ∀ p ∈ P, W p ⊆ U) :
    (∑ p ∈ P, (W p).card) = ∑ u ∈ U, (P.filter fun p => u ∈ W p).card := by
  calc
    _ = ∑ p ∈ P, (U.filter fun u => u ∈ W p).card := by
      apply sum_congr rfl
      intro p hp
      congr 1
      ext u
      simp only [mem_filter]
      exact ⟨fun hu => ⟨hW p hp hu,hu⟩,And.right⟩
    _ = _ := by simp only [card_filter]; rw [sum_comm]

/-- Label capacity plus ordered off-diagonal collisions bounds all surviving candidates. -/
theorem weighted_defect [DecidableEq Ω] (P : Finset α) (U : Finset Ω) (f : α → β) (W : α → Finset Ω)
    (hW : ∀ p ∈ P, W p ⊆ U) :
    (∑ p ∈ P, (W p).card) ≤ (P.image f).card*U.card +
      ∑ e ∈ collisions P f, (W e.1 ∩ W e.2).card := by
  let alive (u : Ω) := P.filter fun p => u ∈ W p
  let coll := collisions P f
  have per (u : Ω) : (alive u).card ≤ (P.image f).card +
      (coll.filter fun e => u ∈ W e.1 ∩ W e.2).card := by
    apply (defect (alive u) f).trans
    apply Nat.add_le_add (card_le_card (image_subset_image (filter_subset ..))) (card_le_card ?_)
    intro e he
    obtain ⟨hm,hc⟩ := mem_filter.mp he
    obtain ⟨h₁,h₂⟩ := mem_product.mp hm
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp h₁).1,
      (mem_filter.mp h₂).1⟩,hc⟩,mem_inter.mpr ⟨(mem_filter.mp h₁).2,(mem_filter.mp h₂).2⟩⟩
  rw [incidence_sum P U W hW]
  calc
    _ ≤ ∑ u ∈ U, ((P.image f).card + (coll.filter fun e => u ∈ W e.1 ∩ W e.2).card) :=
      sum_le_sum fun u _ => per u
    _ = _ := by
      rw [sum_add_distrib,←incidence_sum coll U (fun e => W e.1 ∩ W e.2)
        (fun e he => inter_subset_left.trans (hW _ (mem_product.mp (mem_filter.mp he).1).1))]
      simp [coll,mul_comm]

def lists {m : ℕ} (k : ℕ) (R : Fin m → Finset Ω) : Finset (Fin m → Fin k → Ω) :=
  Fintype.piFinset fun i => Fintype.piFinset fun _ : Fin k => R i

theorem lists_card {m : ℕ} (k : ℕ) (R : Fin m → Finset Ω) :
    (lists k R).card = ∏ i, (R i).card^k := by simp [lists]

theorem lists_inter {m : ℕ} (k : ℕ) (R S : Fin m → Finset Ω) :
    lists k R ∩ lists k S = lists k (fun i => R i ∩ S i) := by
  ext u
  simp only [lists,mem_inter,Fintype.mem_piFinset]
  exact ⟨fun ⟨h,g⟩ i j => ⟨h i j,g i j⟩,fun h => ⟨fun i j => (h i j).1,fun i j => (h i j).2⟩⟩

/-- Exact independent-list inequality. It permits any finite set of candidates, arbitrary
labels, and arbitrary matching root sets in each coordinate, even for m=0 or k=0. -/
theorem independent_lists (P : Finset α) (U : Finset Ω) (f : α → β)
    (m k : ℕ) (R : α → Fin m → Finset Ω) (hR : ∀ p ∈ P, ∀ i, R p i ⊆ U) :
    (∑ p ∈ P, ∏ i, (R p i).card^k) ≤ (P.image f).card*U.card^(k*m) +
      ∑ e ∈ collisions P f, ∏ i, (R e.1 i ∩ R e.2 i).card^k := by
  have hs (p : α) (hp : p∈P) : lists k (R p) ⊆ lists k (fun _ : Fin m => U) :=
    Fintype.piFinset_subset _ _ (fun i => Fintype.piFinset_subset _ _ (fun _ => hR p hp i))
  have hi := weighted_defect P (lists k (fun _ : Fin m => U)) f (fun p => lists k (R p)) hs
  have hh (e : α × α) : (lists k (R e.1) ∩ lists k (R e.2)).card = ∏ i, (R e.1 i ∩ R e.2 i).card^k := by
    rw [lists_inter k (R e.1) (R e.2),lists_card]
  have heq : (∑ e ∈ collisions P f, (lists k (R e.1) ∩ lists k (R e.2)).card) =
      ∑ e ∈ collisions P f, ∏ i, (R e.1 i ∩ R e.2 i).card^k := sum_congr rfl (fun e _ => hh e)
  rw [heq] at hi
  simpa only [lists_card,prod_const,card_univ,Fintype.card_fin,←pow_mul] using hi

private theorem product_bound {m : ℕ} (hm : 0 < m) (z : Fin m → ℝ) (hz : ∀ i, 0≤z i)
    (b : ℝ) (hab : (∑ i, z i) ≤ (m:ℝ)*b) : (∏ i, z i) ≤ b^m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have avg : (∏ i, z i)^((m:ℝ)⁻¹) ≤ (∑ i, z i)/m := by
    simpa using Real.geom_mean_le_arith_mean univ (fun _ : Fin m => (1:ℝ)) z
      (by simp) (by simpa using hm') (fun i _ => hz i)
  have hnon : 0 ≤ ∏ i, z i := prod_nonneg fun i _ => hz i
  have hh := pow_le_pow_left₀ (Real.rpow_nonneg hnon _)
    (avg.trans ((div_le_iff₀ hm').mpr (by simpa [mul_comm] using hab))) m
  rwa [Real.rpow_inv_natCast_pow hnon hm.ne'] at hh

/-- A numerical form with no independence assumption between two candidates on the same
list. The mean of their coordinate intersection sizes suffices to control their joint mass. -/
theorem quantitative (P : Finset α) (U : Finset Ω) (f : α → β) (m k : ℕ)
    (hm : 0 < m) (R : α → Fin m → Finset Ω) (hR : ∀ p ∈ P, ∀ i, R p i ⊆ U)
    (a b : ℝ) (ha : 0≤a) (hlo : ∀ p ∈ P, ∀ i, a ≤ (R p i).card)
    (hhi : ∀ e ∈ collisions P f, (∑ i, ((R e.1 i ∩ R e.2 i).card:ℝ)) ≤ (m:ℝ)*b) :
    (P.card:ℝ)*a^(k*m) ≤ (P.image f).card*(U.card:ℝ)^(k*m) +
      (collisions P f).card*b^(k*m) := by
  have hi : (∑ p ∈ P, ∏ i, ((R p i).card:ℝ)^k) ≤
      (P.image f).card*(U.card:ℝ)^(k*m) +
      ∑ e ∈ collisions P f, ∏ i, ((R e.1 i ∩ R e.2 i).card:ℝ)^k := by
    exact_mod_cast independent_lists P U f m k R hR
  have h₁ (p) (hp : p∈P) : a^(k*m) ≤ ∏ i, ((R p i).card:ℝ)^k := by
    calc
      _ = ∏ _i : Fin m, a^k := by simp [pow_mul]
      _ ≤ _ := prod_le_prod (fun _ _ => pow_nonneg ha _) (fun i _ => pow_le_pow_left₀ ha (hlo p hp i) k)
  have h₂ (e) (he : e ∈ collisions P f) : (∏ i, ((R e.1 i ∩ R e.2 i).card:ℝ)^k) ≤ b^(k*m) := by
    rw [prod_pow]
    apply (pow_le_pow_left₀ (prod_nonneg (fun _ _ => Nat.cast_nonneg _))
      (product_bound hm _ (fun _ => Nat.cast_nonneg _) b (hhi e he)) k).trans_eq
    rw [←pow_mul,Nat.mul_comm]
  calc
    _ = ∑ _p ∈ P, a^(k*m) := by simp
    _ ≤ _ := sum_le_sum h₁
    _ ≤ _ := hi
    _ ≤ (P.image f).card*(U.card:ℝ)^(k*m) + ∑ _e ∈ collisions P f, b^(k*m) :=
      add_le_add_right (sum_le_sum h₂) _
    _ = _ := by simp

/-- info: 'IndependentLists.independent_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms independent_lists

/-- info: 'IndependentLists.quantitative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms quantitative

end
end IndependentLists
