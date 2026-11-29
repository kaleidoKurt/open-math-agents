import ProjectivePruning
import PencilMatches

/-! Consequence of a failure of the original Erdős 101 statement for noncentral
projectivities. The Euclidean configurations retain their original four-line count. -/
namespace NoncentralSequence
open Finset EuclideanGeometry
open scoped Classical
noncomputable section

/-- Coordinates of the original Euclidean plane in the affine chart (1,x,y). -/
def chart : ℝ² ≃ RealConics.Point where
  toFun p := (p 0,p 1)
  invFun p := !₂[p.1,p.2]
  left_inv p := by ext i; fin_cases i <;> rfl
  right_inv p := rfl

def chartSet (T : Finset ℝ²) := T.map chart.toEmbedding

@[simp] theorem chart_card (T : Finset ℝ²) : (chartSet T).card=T.card := card_map ..

private theorem collinear_zeros (l : RealConics.Line) (hl : l ≠ 0) :
    Collinear ℝ {p : ℝ² | RealConics.lin l (chart p)=0} := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  by_cases h : l 2=0
  · by_cases h' : l 1=0
    · refine ⟨0,0,?_⟩
      intro p hp
      exfalso
      apply hl
      have h0 : l 0 = 0 := by simpa [RealConics.lin,h,h'] using hp
      ext i
      fin_cases i <;> assumption
    · refine ⟨!₂[-l 0 / l 1,0], !₂[0,1], ?_⟩
      intro p hp
      change l 0 + l 1*p 0 + l 2*p 1 = 0 at hp
      have he : l 0 + l 1 * p 0 = 0 := by simpa [h] using hp
      use p 1
      ext i
      fin_cases i
      · change p 0 = p 1*0 + (-l 0 / l 1)
        rw [mul_zero,zero_add,eq_div_iff h']; linarith only [he,mul_comm (p 0) (l 1)]
      · change p 1 = p 1*1+0
        ring
  · refine ⟨!₂[0,-l 0 / l 2], !₂[1,-l 1 / l 2], ?_⟩
    intro p hp
    have he : l 0 + l 1*p 0 + l 2*p 1 = 0 := hp
    use p 0
    ext i
    fin_cases i
    · change p 0 = p 0*1+0
      ring
    · change p 1 = p 0*(-l 1 / l 2) + (-l 0 / l 2)
      field_simp [h]
      linarith only [he, mul_comm (p 1) (l 2), mul_comm (p 0) (l 1)]

/-- The original no-five condition implies the cap on the zero set of every
nonzero affine linear form used by the conic theorem. -/
theorem cap_chart {T : Finset ℝ²} (hcap : NonCollinearFor 5 (T : Set ℝ²)) :
    RealConics.CapFour (chartSet T) := by
  intro l hl
  rw [RealConics.lineTrace,chartSet,filter_map,card_map]
  by_contra! h
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq (show 5 ≤ _ from h)
  apply hcap (S : Set ℝ²) (coe_subset.mpr (hS.trans (filter_subset ..))) S.finite_toSet
    (by simpa using hs)
  exact (collinear_zeros l hl).subset (fun _ hp => (mem_filter.mp (hS hp)).2)

/-- One moved source and target, with eligibility of the matrix included in
the relation required by the combinatorial pruning theorem. -/
def move (p : ℝ²) (g : RealConics.Mat) (x y : ℝ²) : Prop :=
  g.det ≠ 0 ∧ RealConics.NoncentralAt (chart p) g ∧
    RealConics.Maps g (chart x) (chart y) ∧ chart x ≠ chart y ∧
    RealConics.lin (RealConics.through (chart p) (chart x)) (chart y) = 0

theorem match_eq {T : Finset ℝ²} {p : ℝ²} {g : RealConics.Mat} (hg : g.det ≠ 0)
    (hn : RealConics.NoncentralAt (chart p) g) :
    ProjectivePruning.matchCount move T p g =
      (RealConics.sources (chartSet T) (chart p) g).card := by
  rw [ProjectivePruning.matchCount,RealConics.sources,chartSet,filter_map,card_map]
  apply congrArg Finset.card
  ext x
  constructor
  · intro hx
    obtain ⟨hx,y,hy,hm⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,chart y,mem_map.mpr ⟨y,hy,rfl⟩,hm.2.2⟩
  · intro hx
    obtain ⟨hx,y,hy,hm⟩ := mem_filter.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
    exact mem_filter.mpr ⟨hx,z,hz,hg,hn,hm⟩

private theorem witness {T : Finset ℝ²} {p : ℝ²} {g : RealConics.Mat}
    (h : 0 < ProjectivePruning.matchCount move T p g) :
    g.det ≠ 0 ∧ RealConics.NoncentralAt (chart p) g := by
  obtain ⟨x,hx⟩ := card_pos.mp h
  obtain ⟨_,y,_,hy⟩ := mem_filter.mp hx
  exact ⟨hy.1,hy.2.1⟩

/-- For n≥9j² there are at most 8j² marked centers matching n/j or more
sources. The same bound applies to all eligible matrices simultaneously. -/
theorem marked_bound (T : Finset ℝ²) (j : ℕ) (hj : 0<j) (hn : 9*j^2 ≤ T.card)
    (hcap : NonCollinearFor 5 (T : Set ℝ²)) :
    (ProjectivePruning.marked move T j).card ≤ 8*j^2 := by
  let t := T.card ⌈/⌉ j
  let P := ProjectivePruning.marked move T j
  have hceil : T.card ≤ j*t := (ceilDiv_le_iff_le_mul hj).mp (le_refl t)
  have h9 : 9*j ≤ t := Nat.le_of_mul_le_mul_left (c := j) (by
    calc j*(9*j) = 9*j^2 := by ring
         _ ≤ _ := hn.trans hceil) hj
  have ht : 9 ≤ t := (Nat.le_mul_of_pos_right 9 hj).trans h9
  have hgap : 8*T.card ≤ t^2 := calc
    _ ≤ 8*(j*t) := Nat.mul_le_mul_left 8 hceil
    _ = (8*j)*t := (Nat.mul_assoc ..).symm
    _ ≤ t*t := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right j (by decide : 8≤9)).trans h9)
    _ = _ := (sq _).symm
  have hPT : chartSet P ⊆ chartSet T := map_subset_map.mpr (filter_subset ..)
  have hmatches (z : RealConics.Point) (hz : z ∈ chartSet P) :
      ∃ g : RealConics.Mat, g.det ≠ 0 ∧ RealConics.NoncentralAt z g ∧
        t ≤ (RealConics.sources (chartSet T) z g).card := by
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hz
    obtain ⟨_,g,hg⟩ := mem_filter.mp hp
    have hl : t ≤ ProjectivePruning.matchCount move T p g := (ceilDiv_le_iff_le_mul hj).mpr hg
    have ⟨h₁,h₂⟩ := witness (lt_of_lt_of_le (show 0<t by omega) hl)
    exact ⟨g,h₁,h₂,(match_eq h₁ h₂) ▸ hl⟩
  have hb := RealConics.noncentral_tail (chartSet T) (chartSet P) hPT (cap_chart hcap) t ht
    (by simpa using hgap) hmatches
  simp only [chart_card] at hb
  have hmul : P.card*t^2 ≤ (8*j^2)*t^2 := calc
    _ ≤ 8*T.card^2 := hb
    _ ≤ 8*(j*t)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hceil 2)
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos (show 0<t by omega) 2)

/-- A failure of the exact original Erdős statement yields a fixed density of
four-point lines along a sequence in which every marked center and every
invertible noncentral matrix move a strictly vanishing fraction of sources. -/
theorem counterexample_sequence (hfail : ¬ (type_of% @Erdos101.erdos_101)) :
    ∃ c : ℕ, 0<c ∧ ∃ S : ℕ → Finset ℝ², ∀ j : ℕ, j+1 ≤ (S j).card ∧
      NonCollinearFor 5 (S j : Set ℝ²) ∧
      (S j).card^2 ≤ c * (linesWithPointsFor 4 (S j : Set ℝ²)).ncard ∧
      ∀ p ∈ S j, ∀ g : RealConics.Mat, g.det ≠ 0 →
        ¬ RealConics.PreservesPencil (chart p) g →
        (j+1)*(RealConics.sources (chartSet (S j)) (chart p) g).card < (S j).card := by
  have hs (j b : ℕ) (hj : 0<j) (_ : 0<b) :
      ∃ N : ℕ, ∀ T : Finset ℝ², N≤T.card → NonCollinearFor 5 (T : Set ℝ²) →
        b*(ProjectivePruning.marked move T j).card ≤ T.card := by
    refine ⟨max (9*j^2) (b*(8*j^2)),?_⟩
    intro T hT hcap
    exact (Nat.mul_le_mul_left b (marked_bound T j hj ((le_max_left ..).trans hT) hcap)).trans
      ((le_max_right ..).trans hT)
  obtain ⟨c,hc,S,hS⟩ := ProjectivePruning.counterexample_sequence move hs hfail
  refine ⟨c,hc,S,?_⟩
  intro j
  obtain ⟨hN,hcap,hd,hsmall⟩ := hS j
  refine ⟨hN,hcap,hd,?_⟩
  intro p hp g hg hnp
  have hn := (RealConics.noncentral_iff_not_preserves _ _).mpr hnp
  rw [←match_eq hg hn]
  exact hsmall p hp g

/-- info: 'NoncentralSequence.cap_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cap_chart
/-- info: 'NoncentralSequence.marked_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms marked_bound
/-- info: 'NoncentralSequence.counterexample_sequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms counterexample_sequence

end
end NoncentralSequence
