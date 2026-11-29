import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1
import Mathlib

/-! Finite counting for the registered off-diagonal curve-overlap step.

The written geometric argument supplies bounded-degree endpoint curves, a bounded
number of labels per curve, and linearly many exceptional ordered pairs. This file
checks the passage from those geometric data to the full registered statement. -/

namespace CurveOverlapCertificate

open Finset EuclideanGeometry MvPolynomial
open scoped Classical
noncomputable section

abbrev Pair := ℝ² × ℝ²

def off (S : Finset ℝ²) : Finset Pair :=
  (S ×ˢ S).filter (fun v => v.1 ≠ v.2)

def related (S : Finset ℝ²) (u v : Pair) : Prop :=
  ∃ z ∈ S, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
    line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
    z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]

def neighbors (S : Finset ℝ²) (v : Pair) : Finset Pair :=
  (S ×ˢ S).filter (fun u => related S u v)

/-- Each good pair receives a label for its endpoint curve. Its support is the
finite set of marked ordered pairs on that curve. The two projections bound how
many good pairs have the same label. -/
structure Certificate (S : Finset ℝ²) (B : ℕ) where
  bad : Finset Pair
  bad_subset : bad ⊆ off S
  bad_linear : bad.card ≤ B * S.card
  label : Pair → ℕ
  support : ℕ → Finset Pair
  missed : ∀ v ∈ off S \ bad, (neighbors S v \ support (label v)).card ≤ B
  intersect : ∀ i j, i ≠ j → (support i ∩ support j).card ≤ B
  multiplicity : ∀ v ∈ off S \ bad,
    ((off S \ bad).filter (fun t => label t = label v)).card ≤ B

private theorem intersection_bound {α : Type*} [DecidableEq α]
    (X Y P Q : Finset α) (B : ℕ)
    (hx : (X \ P).card ≤ B) (hy : (Y \ Q).card ≤ B) (hp : (P ∩ Q).card ≤ B) :
    (X ∩ Y).card ≤ 3 * B := by
  have hs : X ∩ Y ⊆ ((X \ P) ∪ (Y \ Q)) ∪ (P ∩ Q) := by
    intro a ha
    simp only [mem_inter] at ha
    simp only [mem_union, mem_sdiff, mem_inter]
    by_cases hP : a ∈ P
    · by_cases hQ : a ∈ Q
      · exact Or.inr ⟨hP, hQ⟩
      · exact Or.inl (Or.inr ⟨ha.2, hQ⟩)
    · exact Or.inl (Or.inl ⟨ha.1, hP⟩)
  have h₁ := card_le_card hs
  have h₂ := card_union_le ((X \ P) ∪ (Y \ Q)) (P ∩ Q)
  have h₃ := card_union_le (X \ P) (Y \ Q)
  omega

theorem bounded_partners {S : Finset ℝ²} {B : ℕ} (c : Certificate S B)
    {v : Pair} (hv : v ∈ off S \ c.bad) :
    ((off S \ c.bad).filter (fun t =>
      3 * B < ((S ×ˢ S).filter (fun u => related S u v ∧ related S u t)).card)).card ≤ B := by
  apply (card_le_card ?_).trans (c.multiplicity v hv)
  intro t ht
  obtain ⟨hgood, hrich⟩ := mem_filter.mp ht
  refine mem_filter.mpr ⟨hgood, ?_⟩
  by_contra hne
  have cap := intersection_bound (neighbors S v) (neighbors S t)
    (c.support (c.label v)) (c.support (c.label t)) B
    (c.missed v hv) (c.missed t hgood) (c.intersect _ _ (Ne.symm hne))
  have heq : (S ×ˢ S).filter (fun u => related S u v ∧ related S u t) =
      neighbors S v ∩ neighbors S t := by
    ext u
    simp [neighbors, Finset.mem_filter]
    tauto
  rw [heq] at hrich
  omega

/-- The geometric assertion in the written proof, stated on the exact input
sets and real polynomials of the registered problem. A common bound can absorb
the finitely many degree-dependent constants. -/
def GeometricBound : Prop :=
  ∀ d : ℕ, ∃ B : ℕ, ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree →
      F.totalDegree ≤ d → (∀ p ∈ S, eval (fun i => p i) F = 0) →
      Nonempty (Certificate S B)

theorem registered (h : GeometricBound) :
    _root_.OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1.H2 := by
  intro d η hη
  obtain ⟨B, supply⟩ := h d
  obtain ⟨N, hN⟩ := exists_nat_ge ((B : ℝ) / η)
  refine ⟨3 * B, N, ?_⟩
  intro n hn S hSn hcap F hF h₄ hd hvan
  obtain ⟨c⟩ := supply S hcap F hF h₄ hd hvan
  refine ⟨c.bad, c.bad_subset, ?_, ?_⟩
  · have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hB : (B : ℝ) ≤ (n : ℝ) * η := (div_le_iff₀ hη).mp (hN.trans hn')
    have hcard : (c.bad.card : ℝ) ≤ (B : ℝ) * (n : ℝ) := by
      exact_mod_cast (c.bad_linear.trans (Nat.mul_le_mul_left B hSn))
    calc
      (c.bad.card : ℝ) ≤ (B : ℝ) * (n : ℝ) := hcard
      _ ≤ ((n : ℝ) * η) * n := mul_le_mul_of_nonneg_right hB (by positivity)
      _ = η * (n : ℝ)^2 := by ring
  · intro v hv
    refine (card_le_card ?_).trans
      ((bounded_partners c hv).trans (show B ≤ 3 * B by omega))
    intro t ht
    obtain ⟨hgood, hrich⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨hgood, hrich.trans_eq ?_⟩
    apply congrArg Finset.card
    ext u
    exact ⟨fun hu => mem_filter.mpr (mem_filter.mp hu),
      fun hu => mem_filter.mpr (mem_filter.mp hu)⟩

private theorem diagonal :
    _root_.OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1.H1 := by
  intro S v hdiag
  obtain ⟨p,q⟩ := v
  change p = q at hdiag
  subst q
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro u hu
  obtain ⟨z, _, _, _, _, hzp, _, _, hne, h₁, h₂⟩ := (mem_filter.mp hu).2
  have e₁ : line[ℝ,z,p] = line[ℝ,u.1,p] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne h₁ (right_mem_affineSpan_pair ℝ u.1 p) hzp
  have e₂ : line[ℝ,z,p] = line[ℝ,u.2,p] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne h₂ (right_mem_affineSpan_pair ℝ u.2 p) hzp
  exact hne (e₁.symm.trans e₂)

/-- The same certificate supplies the preceding registered all-pairs estimate. -/
theorem all_pairs_registered (h : GeometricBound) :
    _root_.OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2.H1 :=
  _root_.OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1.main diagonal (registered h)

end
end CurveOverlapCertificate
