import Mathlib

/-! A product estimate for finite families of coordinate choices sharing the same label. -/
namespace ProductPalettes
open Finset
open scoped Classical
noncomputable section
variable {ι τ : Type*}

/-- Weighted labels are allowed. The common multiplier K is paid once for the whole
product. No division by a factor size is used. -/
theorem weighted (I : Finset ι) (P : Finset τ) (n U : ι → ℝ) (c : ι → τ → ℝ)
    (w : τ → ℝ) (K : ℝ) (hw : ∀ p ∈ P, 0 ≤ w p)
    (hn : ∀ i ∈ I, 0 ≤ n i) (hU : ∀ i ∈ I, 0 ≤ U i)
    (hc : ∀ i ∈ I, ∀ p ∈ P, 0 ≤ c i p ∧ c i p ≤ U i)
    (hs : ∀ i ∈ I, (∑ p ∈ P, w p*c i p) ≤ K*U i) :
    (∑ p ∈ P, w p*((∏ i ∈ I, (n i+c i p))-∏ i ∈ I, n i)) ≤
      K*((∏ i ∈ I, (n i+U i))-∏ i ∈ I, n i) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have ins (i : ι) (hi : i∈I) : i∈insert a I := mem_insert_of_mem hi
    let N := ∏ i ∈ I, n i
    let D (p : τ) := (∏ i ∈ I, (n i+c i p))-N
    let E := (∏ i ∈ I, (n i+U i))-N
    have hI : (∑ p ∈ P, w p*D p) ≤ K*E := ih
      (fun i hi => hn i (ins i hi)) (fun i hi => hU i (ins i hi))
      (fun i hi => hc i (ins i hi)) (fun i hi => hs i (ins i hi))
    have hNp : 0≤N := prod_nonneg fun i hi => hn i (ins i hi)
    have hDp (p : τ) (hp : p∈P) : 0≤D p := sub_nonneg.mpr (prod_le_prod
      (fun i hi => hn i (ins i hi)) (fun i hi => le_add_of_nonneg_right (hc i (ins i hi) p hp).1))
    have hrow (p : τ) (hp : p∈P) :
        w p*((n a+c a p)*(∏ i ∈ I, (n i+c i p))-n a*N) ≤
          (n a+U a)*(w p*D p) + N*(w p*c a p) := calc
      _ = (n a+c a p)*(w p*D p) + N*(w p*c a p) := by dsimp [D]; ring
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right
        (add_le_add_right (hc a (mem_insert_self ..) p hp).2 _) (mul_nonneg (hw p hp) (hDp p hp))) _
    simp only [prod_insert ha]
    calc
      _ ≤ ∑ p ∈ P, ((n a+U a)*(w p*D p)+N*(w p*c a p)) := sum_le_sum hrow
      _ = (n a+U a)*(∑ p ∈ P, w p*D p) + N*(∑ p ∈ P, w p*c a p) := by
        rw [sum_add_distrib,←mul_sum,←mul_sum]
      _ ≤ (n a+U a)*(K*E) + N*(K*U a) := add_le_add
        (mul_le_mul_of_nonneg_left hI (add_nonneg (hn a (mem_insert_self ..)) (hU a (mem_insert_self ..))))
        (mul_le_mul_of_nonneg_left (hs a (mem_insert_self ..)) hNp)
      _ = _ := by dsimp [E,N]; ring

/-- Integer counts, including zero-sized factors and the empty product. -/
theorem count (I : Finset ι) (P : Finset τ) (n U : ι → ℕ) (c : ι → τ → ℕ) (K : ℕ)
    (hc : ∀ i ∈ I, ∀ p ∈ P, c i p ≤ U i)
    (hs : ∀ i ∈ I, ∑ p ∈ P, c i p ≤ K*U i) :
    (∑ p ∈ P, ((∏ i ∈ I, (n i+c i p))-∏ i ∈ I, n i)) ≤
      K*((∏ i ∈ I, (n i+U i))-∏ i ∈ I, n i) := by
  have h := weighted I P (fun i => (n i:ℝ)) (fun i => (U i:ℝ))
    (fun i p => (c i p:ℝ)) (fun _ => (1:ℝ)) K (by simp)
    (fun _ _ => Nat.cast_nonneg _) (fun _ _ => Nat.cast_nonneg _)
    (fun i hi p hp => ⟨Nat.cast_nonneg _, by exact_mod_cast hc i hi p hp⟩)
    (fun i hi => by simpa using (show (∑ p ∈ P, (c i p:ℝ)) ≤ (K:ℝ)*U i by exact_mod_cast hs i hi))
  have hprod (f : ι→ℕ) : (∏ i ∈ I, n i) ≤ ∏ i ∈ I, (n i+f i) :=
    prod_le_prod' fun i _ => Nat.le_add_right _ _
  have cast_diff (f : ι→ℕ) :
      ((((∏ i ∈ I, (n i+f i))-∏ i ∈ I, n i):ℕ):ℝ) =
        ((∏ i ∈ I, ((n i:ℝ)+f i))-∏ i ∈ I, (n i:ℝ)) := by
    rw [Nat.cast_sub (hprod f)]
    push_cast
    rfl
  apply Nat.cast_le (α:=ℝ).mp
  push_cast only [Nat.cast_sum,Nat.cast_mul]
  simp only [cast_diff]
  simpa only [one_mul] using h

private theorem factor_decay (n u : ℕ) (hu : 6*u ≤ n*(n-1)) :
    (if 2 ≤ n then 2 else 1)*(n+u) ≤ n^2 := by
  rw [Nat.mul_sub,Nat.mul_one] at hu
  by_cases hn : 2≤n
  · rw [if_pos hn,sq]
    by_cases he : n=2
    · subst n; omega
    · have h3 := Nat.mul_le_mul_right n (show 3≤n by omega)
      omega
  · rw [if_neg hn]
    interval_cases n <;> omega

/-- A cap-four application of the count estimate: each nontrivial coordinate supplies
a factor of two in the normalized bound. The numerator hypothesis permits any subfamily
of the counted ordered pairs. -/
theorem cap_four_decay (I : Finset ι) (P : Finset τ) (n U : ι → ℕ)
    (c : ι → τ → ℕ) (L : ℕ)
    (hc : ∀ i ∈ I, ∀ p ∈ P, c i p ≤ U i)
    (hs : ∀ i ∈ I, ∑ p ∈ P, c i p ≤ 6*U i)
    (hu : ∀ i ∈ I, 6*U i ≤ n i*(n i-1))
    (hL : 12*L ≤ ∑ p ∈ P, ((∏ i ∈ I, (n i+c i p))-∏ i ∈ I, n i)) :
    2^(I.filter (fun i => 2≤n i)).card*(2*L+∏ i ∈ I, n i) ≤ (∏ i ∈ I, n i)^2 := by
  let N := ∏ i ∈ I, n i
  let M := ∏ i ∈ I, (n i+U i)
  have hNM : N ≤ M := prod_le_prod' fun _ _ => Nat.le_add_right ..
  have hbound : 12*L ≤ 6*(M-N) := hL.trans (count I P n U c 6 hc hs)
  have hL' : 2*L+N ≤ M := by omega
  let q (i : ι) : ℕ := if 2≤n i then 2 else 1
  have hp : (∏ i ∈ I, q i)*M ≤ N^2 := calc
    _ = ∏ i ∈ I, q i*(n i+U i) := (prod_mul_distrib ..).symm
    _ ≤ ∏ i ∈ I, n i^2 := prod_le_prod' fun i hi => factor_decay (n i) (U i) (hu i hi)
    _ = _ := prod_pow ..
  have hq : (∏ i ∈ I, q i)=2^(I.filter (fun i => 2≤n i)).card := by
    change (∏ i ∈ I, if 2≤n i then 2 else 1) = _
    rw [←prod_filter]
    simp
  rw [←hq]
  exact (Nat.mul_le_mul_left _ hL').trans hp

/-- Passing to a subset of density at least 1/q costs at most q² in the
normalized estimate, provided that its counted lines persist in the product. -/
theorem dense_subset (h L' L N S q : ℕ) (hp : 2^h*(2*L+N) ≤ N^2)
    (hl : L' ≤ L) (hn : S ≤ N) (hd : N ≤ q*S) :
    2^h*(2*L'+S) ≤ q^2*S^2 := calc
  _ ≤ 2^h*(2*L+N) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left 2 hl) hn)
  _ ≤ N^2 := hp
  _ ≤ (q*S)^2 := Nat.pow_le_pow_left hd 2
  _ = _ := mul_pow ..

/-- Every four-point carrier in a subset is also a four-point carrier in the
ambient configuration when every ambient trace has size at most four. -/
theorem four_trace_mono {α : Type*} (G : Finset ι) (C : ι → Set α) (S T : Finset α)
    (hst : S ⊆ T) (hcap : ∀ i ∈ G, (T.filter (fun x => x ∈ C i)).card ≤ 4) :
    G.filter (fun i => (S.filter (fun x => x ∈ C i)).card = 4) ⊆
    G.filter (fun i => (T.filter (fun x => x ∈ C i)).card = 4) := by
  intro i hi
  obtain ⟨hi, hs⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi, le_antisymm (hcap i hi)
    (hs ▸ card_le_card (filter_subset_filter (fun x => x ∈ C i) hst))⟩

/-- info: 'ProductPalettes.weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms weighted
/-- info: 'ProductPalettes.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms count
/-- info: 'ProductPalettes.cap_four_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cap_four_decay
/-- info: 'ProductPalettes.dense_subset' depends on axioms: [propext] -/
#guard_msgs in
#print axioms dense_subset
/-- info: 'ProductPalettes.four_trace_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms four_trace_mono

end
end ProductPalettes
