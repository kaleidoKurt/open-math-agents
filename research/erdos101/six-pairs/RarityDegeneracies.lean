import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2
import Mathlib

/-! The real marked incidence rows discarded before applying the generic
secant argument. All counts use the site's two full crossing predicates. -/
namespace MarkedRarity
open EuclideanGeometry

/-- The incidence witnessed by a specified intersection z. -/
def Cross (u v : ℝ² × ℝ²) (z : ℝ²) : Prop :=
  u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
    line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
    z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]

end MarkedRarity

namespace RarityDegeneracies

open EuclideanGeometry MarkedRarity Finset
open scoped Classical
noncomputable section

def marks (S : Finset ℝ²) (x y : ℝ²) := S.filter (fun p => p ∈ line[ℝ,x,y])

private theorem cap {S : Finset ℝ²} (h : NonCollinearFor 5 (S : Set ℝ²)) (x y : ℝ²) :
    (marks S x y).card ≤ 4 := OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2.line_card_le_four h x y

def sameWitness (S : Finset ℝ²) (y p w q : ℝ²) := (S ×ˢ S).filter fun u =>
  ∃ z ∈ S, Cross u (y,p) z ∧ Cross u (w,q) z

def sameLine (S : Finset ℝ²) (y p w q : ℝ²) := (S ×ˢ S).filter fun u =>
  ∃ z ∈ S, ∃ s ∈ S, Cross u (y,p) z ∧ Cross u (w,q) s ∧
    line[ℝ,u.2,p] = line[ℝ,u.2,q]

private theorem recover_left {a y z : ℝ²} (h : z ∈ line[ℝ,a,y]) (hne : z ≠ y) :
    a ∈ line[ℝ,y,z] := by
  rw [affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ a y) h hne.symm]
  exact left_mem_affineSpan_pair ..

private theorem band {S : Finset ℝ²} (hc : NonCollinearFor 5 (S : Set ℝ²)) (x y p : ℝ²) :
    ((marks S x y).biUnion (fun z => marks S p z)).card ≤ 16 :=
  (Finset.card_biUnion_le_card_mul _ _ 4 (fun z _ => cap hc p z)).trans
    (Nat.mul_le_mul_right 4 (cap hc x y))

theorem sameWitness_card {S : Finset ℝ²} (hc : NonCollinearFor 5 (S : Set ℝ²))
    (y p w q : ℝ²) (hyw : y ≠ w) : (sameWitness S y p w q).card ≤ 64 := by
  have cover : sameWitness S y p w q ⊆
      marks S y w ×ˢ ((marks S y w).biUnion fun z => marks S p z) := by
    intro u hu
    obtain ⟨huS,z,hz,h₁,h₂⟩ := Finset.mem_filter.mp hu
    obtain ⟨_,_,hza,hzy,_,hzp,_,hay,hbp⟩ := h₁
    obtain ⟨_,_,_,_,_,_,_,haw,_⟩ := h₂
    have e₁ : line[ℝ,u.1,z] = line[ℝ,u.1,y] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ..) hay hza.symm
    have e₂ : line[ℝ,u.1,z] = line[ℝ,u.1,w] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ..) haw hza.symm
    have ey : y ∈ line[ℝ,u.1,z] := e₁ ▸ right_mem_affineSpan_pair ℝ u.1 y
    have ew : w ∈ line[ℝ,u.1,z] := e₂ ▸ right_mem_affineSpan_pair ℝ u.1 w
    have e := affineSpan_pair_eq_of_mem_of_mem_of_ne ey ew hyw
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_product.mp huS).1,
      e ▸ left_mem_affineSpan_pair ℝ u.1 z⟩, Finset.mem_biUnion.mpr ⟨z,
      Finset.mem_filter.mpr ⟨hz,e ▸ right_mem_affineSpan_pair ℝ u.1 z⟩,
      Finset.mem_filter.mpr ⟨(Finset.mem_product.mp huS).2,recover_left hbp hzp⟩⟩⟩
  exact (Finset.card_le_card cover).trans ((Finset.card_product ..).le.trans
    (Nat.mul_le_mul (cap hc y w) (band hc y w p)))

theorem sameLine_card {S : Finset ℝ²} (hc : NonCollinearFor 5 (S : Set ℝ²))
    (y p w q : ℝ²) (hpq : p ≠ q) : (sameLine S y p w q).card ≤ 64 := by
  have cover : sameLine S y p w q ⊆
      ((marks S p q).biUnion fun z => marks S y z) ×ˢ marks S p q := by
    intro u hu
    obtain ⟨huS,z,hz,s,_,h₁,_,lineEq⟩ := Finset.mem_filter.mp hu
    obtain ⟨_,_,_,hzy,_,_,_,hay,hbp⟩ := h₁
    have hq : q ∈ line[ℝ,u.2,p] := lineEq ▸ right_mem_affineSpan_pair ℝ u.2 q
    have e := affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ u.2 p) hq hpq
    exact Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨z,
      Finset.mem_filter.mpr ⟨hz,e ▸ hbp⟩,
      Finset.mem_filter.mpr ⟨(Finset.mem_product.mp huS).1,recover_left hay hzy⟩⟩,
      Finset.mem_filter.mpr ⟨(Finset.mem_product.mp huS).2,e ▸ left_mem_affineSpan_pair ℝ u.2 p⟩⟩
  exact (Finset.card_le_card cover).trans ((Finset.card_product ..).le.trans
    (Nat.mul_le_mul (band hc p q y) (cap hc p q)))

#print axioms sameWitness_card
#print axioms sameLine_card
end
end RarityDegeneracies
