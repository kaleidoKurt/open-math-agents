import MergedBoundedRatios

/-! Constant affine division patterns in sets with no five collinear points.

The bounded triangle-ratio theorem used below is the merged solution to
Erdos101.erdos_101.R2.H2, PR 38197 by @yves-pires. The upstream source credits
@ubuwaits for the additive-growth, projective-lift and triangle-ratio arguments
and Adam McKenna for the adapted dependent-random-choice lemmas. -/
namespace FixedDivision
open EuclideanGeometry Finset SimpleGraph.TripartiteFromTriangles
open scoped Classical
noncomputable section

/-- info: 'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OMA.solution

/-- All ordered triples witnessing one affine division, including diagonal triples. -/
def records (S : Finset ℝ²) (t : ℝ) : Finset (S × S × S) :=
  univ.filter fun e => (1-t) • (e.1 : ℝ²) + t • (e.2.1 : ℝ²) = (e.2.2 : ℝ²)

/-- The same relation restricted to triples of pairwise-distinct points. -/
def distinctRecords (S : Finset ℝ²) (t : ℝ) : Finset (S × S × S) :=
  (records S t).filter fun e => e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2

private theorem equation {S : Finset ℝ²} {t : ℝ} {x y z : S}
    (h : (x,y,z) ∈ records S t) : (1-t) • (x : ℝ²) + t • (y : ℝ²) = (z : ℝ²) :=
  (mem_filter.mp h).2

theorem records_disjoint (S : Finset ℝ²) {t : ℝ} (ht : t ≠ 0) (ht₁ : t ≠ 1) :
    ExplicitDisjoint (records S t) := by
  have ha : 1-t ≠ 0 := sub_ne_zero.mpr ht₁.symm
  constructor
  · intro x y z x' h h'
    have hxy := add_right_cancel ((equation h).trans (equation h').symm)
    apply Subtype.ext
    simpa [smul_smul,ha] using congrArg (fun w : ℝ² => (1-t)⁻¹ • w) hxy
  · intro x y z y' h h'
    have hxy := add_left_cancel ((equation h).trans (equation h').symm)
    apply Subtype.ext
    simpa [smul_smul,ht] using congrArg (fun w : ℝ² => t⁻¹ • w) hxy
  · intro x y z z' h h'
    exact Subtype.ext ((equation h).symm.trans (equation h'))

/-- The threshold precedes the choice of t. The bound also counts all the
diagonal triples (x,x,x). -/
theorem uniform (δ : ℝ) (hδ : 0 < δ) : ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ t : ℝ, t ≠ 0 → t ≠ 1 → ((records S t).card : ℝ) < δ * (S.card : ℝ)^2 := by
  obtain ⟨N,hN⟩ := OMA.solution 1 δ hδ
  refine ⟨N,?_⟩
  intro S hn hcap t ht ht₁
  let A := Units.mk0 (1-t) (sub_ne_zero.mpr ht₁.symm)
  let B := Units.mk0 t ht
  refine hN S hn hcap (records S t) (records_disjoint S ht ht₁)
    (fun _ _ => A) (fun _ _ => B) (fun _ _ => B/A) ?_ ({1} : Finset ℝˣ) (by simp) ?_
  · rintro ⟨x,y,z⟩ he
    exact ⟨by simp [A,B],equation he,rfl⟩
  · intro _ _ _ _ _ _
    apply mem_singleton.mpr
    change A*(B/A)/B = 1
    rw [mul_comm A]
    simp

theorem uniform_distinct (δ : ℝ) (hδ : 0 < δ) : ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ t : ℝ, t ≠ 0 → t ≠ 1 → ((distinctRecords S t).card : ℝ) < δ * (S.card : ℝ)^2 := by
  obtain ⟨N,hN⟩ := uniform δ hδ
  refine ⟨N,fun S hn hcap t ht ht₁ => lt_of_le_of_lt ?_ (hN S hn hcap t ht ht₁)⟩
  exact_mod_cast card_filter_le ..

private theorem card_le_square (S : Finset ℝ²) (t : ℝ) : (records S t).card ≤ S.card^2 := by
  let f (e : S × S × S) := (e.1,e.2.1)
  calc
    _ ≤ (univ : Finset (S × S)).card := by
      apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
      rintro ⟨x,y,z⟩ h ⟨x',y',z'⟩ h' heq
      obtain rfl : x = x' := congrArg Prod.fst heq
      obtain rfl : y = y' := congrArg Prod.snd heq
      obtain rfl : z = z' := Subtype.ext ((equation h).symm.trans (equation h'))
      rfl
    _ = _ := by simp [sq]

/-- Each chart can use its own real division parameter. The constant multiplying
the total number of chart points absorbs every chart below the uniform threshold. -/
theorem chart_sum (δ : ℝ) (hδ : 0 < δ) : ∃ N : ℕ, ∀ {ι : Type*} (I : Finset ι)
    (S : ι → Finset ℝ²) (t : ι → ℝ),
    (∀ i ∈ I, NonCollinearFor 5 (S i : Set ℝ²) ∧ t i ≠ 0 ∧ t i ≠ 1) →
    (∑ i ∈ I, ((records (S i) (t i)).card : ℝ)) ≤
      δ * (∑ i ∈ I, ((S i).card : ℝ))^2 + N * (∑ i ∈ I, ((S i).card : ℝ)) := by
  obtain ⟨N,hN⟩ := uniform δ hδ
  refine ⟨N,?_⟩
  intro ι I S t hcharts
  let M := ∑ i ∈ I, ((S i).card : ℝ)
  have hlocal (i) (hi : i ∈ I) : ((records (S i) (t i)).card : ℝ) ≤
      (δ*M+N)*(S i).card := by
    have hiM : ((S i).card : ℝ) ≤ M :=
      single_le_sum (fun (j : ι) _ => Nat.cast_nonneg (α := ℝ) (S j).card) hi
    have hn : 0 ≤ ((S i).card : ℝ) := Nat.cast_nonneg _
    by_cases hsize : N ≤ (S i).card
    · have hs := hN (S i) hsize (hcharts i hi).1 (t i) (hcharts i hi).2.1 (hcharts i hi).2.2
      have hm : δ*(S i).card ≤ δ*M+N := by
        linarith only [mul_le_mul_of_nonneg_left hiM hδ.le,Nat.cast_nonneg (α := ℝ) N]
      exact hs.le.trans (by simpa [sq,mul_assoc] using mul_le_mul_of_nonneg_right hm hn)
    · have hsq : ((records (S i) (t i)).card : ℝ) ≤ ((S i).card : ℝ)^2 := by
        exact_mod_cast card_le_square (S i) (t i)
      have hN' : ((S i).card : ℝ) ≤ N := by exact_mod_cast (show (S i).card ≤ N by omega)
      have hnon : 0 ≤ M := hiM.trans' hn
      have hm : ((S i).card : ℝ) ≤ δ*M+N := by linarith only [hN',mul_nonneg hδ.le hnon]
      exact hsq.trans (by simpa [sq] using mul_le_mul_of_nonneg_right hm hn)
  calc
    _ ≤ ∑ i ∈ I, (δ*M+N)*(S i).card := sum_le_sum hlocal
    _ = (δ*M+N)*M := (mul_sum ..).symm
    _ = _ := by dsimp [M]; ring

/-- Uniformly over any number of charts, total chart size at most Cn gives
o(n²) ordered fixed-division triples, with a separate parameter in each chart. -/
theorem uniform_chart_sum (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) : ∃ K : ℕ,
    ∀ n : ℕ, K ≤ n → ∀ {ι : Type*} (I : Finset ι) (S : ι → Finset ℝ²) (t : ι → ℝ),
    (∀ i ∈ I, NonCollinearFor 5 (S i : Set ℝ²) ∧ t i ≠ 0 ∧ t i ≠ 1) →
    (∑ i ∈ I, ((S i).card : ℝ)) ≤ C*n →
    (∑ i ∈ I, ((records (S i) (t i)).card : ℝ)) < ε*(n : ℝ)^2 := by
  let H := C+1
  have hH : 0 < H := by dsimp [H]; linarith
  let δ := ε/(2*H^2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N,hN⟩ := chart_sum δ hδ
  obtain ⟨L,hL⟩ := exists_nat_gt (2*(N:ℝ)*H/ε)
  refine ⟨max 1 L,?_⟩
  intro n hn ι I S t hcharts htotal
  let M := ∑ i ∈ I, ((S i).card : ℝ)
  have hm : 0 ≤ M := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hbound : M ≤ H*n := htotal.trans (mul_le_mul_of_nonneg_right
    (by dsimp [H]; linarith) hnR.le)
  have hfirst : δ*M^2 ≤ (ε/2)*(n : ℝ)^2 := calc
    _ ≤ δ*(H*n)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm hbound 2) hδ.le
    _ = _ := by dsimp [δ]; field_simp [hH.ne']
  have hL' : (L : ℝ) ≤ n := by exact_mod_cast (show L ≤ n by omega)
  have hlinear : (N : ℝ)*H < (ε/2)*n := by
    nlinarith only [(div_lt_iff₀ hε).mp hL,mul_le_mul_of_nonneg_left hL' hε.le]
  have hsecond : (N : ℝ)*M < (ε/2)*(n : ℝ)^2 := calc
    _ ≤ N*(H*n) := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)
    _ = (N*H)*n := by ring
    _ < ((ε/2)*n)*n := mul_lt_mul_of_pos_right hlinear hnR
    _ = _ := by ring
  have hsum := hN I S t hcharts
  change _ ≤ δ*M^2+N*M at hsum
  linarith only [hsum,hfirst,hsecond]

/-- info: 'FixedDivision.uniform_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms uniform_distinct

/-- info: 'FixedDivision.chart_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chart_sum

/-- info: 'FixedDivision.uniform_chart_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms uniform_chart_sum

end
end FixedDivision
