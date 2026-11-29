import Futurum42550
import DPS46366
import Weed64264
import FrozenChild
import OfficialProof

/-! The aligned search with a width-18 seed is equivalent to the original
factorial-square conjecture. The previous implications and seed are those of
futurum-dev (#42550), DPS0340 (#46366), weed1231 (#64257, #64264),
Salofe (#58665), GlobalARB (#52970) and mattdorman.  The imported
proofs retain their authors' bodies under separate names. -/
namespace Erdos396.AlignedParent
open Erdos396.Progression Erdos396.Population727

abbrev Parent := OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1.H2
abbrev Child := OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R2.H2

theorem seeds_of_parent (h : Parent) : ∀ k ≥ 17, seed k := by
  have large := OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1.main Weed64264.solution h
  have aligned := OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1.main DPS46366.solution large
  have step := OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2.main aligned Futurum42550.solution
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact Salofe58665.width18
  | succ k hk prev => exact step k hk prev

/-- One large factorial alignment supplies all powers required at a fixed
smaller width. For an intermediate prime, none of the small window's sites
can be divisible by it, because it already divides n+1. -/
theorem original_of_parent (h : Parent) : type_of% @Erdos727.erdos_727 := by
  apply Erdos727.Aligned.erdos727_iff_aligned.mpr
  intro k
  let t := (k+1)^(k+1) + k + 17
  have ht : 17 ≤ t := by dsimp [t]; omega
  obtain ⟨n,hn,ha,hcheck⟩ := h t ht (seeds_of_parent h t ht)
  have hf : (t+2).factorial ∣ n+1 := (dvd_mul_right _ _).trans ha
  have hkt : k+1 ≤ t+2 := by dsimp [t]; omega
  refine ⟨n,by omega,?_,?_⟩
  · intro p hp hpk
    have hsize : p^(k+1) ≤ t+2 := (Nat.pow_le_pow_left hpk _).trans
      (by dsimp [t]; omega)
    exact (Nat.dvd_factorial (pow_pos hp.pos _) hsize).trans hf
  · intro p hp hpk i hi
    by_cases hd : p ∣ n-i
    · have hv : t+2 < p := by
        by_contra! hsmall
        have hpn := (Nat.dvd_factorial hp.pos hsmall).trans hf
        have hh := Nat.dvd_sub hpn hd
        rw [show n+1-(n-i)=i+1 by omega] at hh
        have := Nat.le_of_dvd (Nat.succ_pos i) hh
        omega
      exact (hcheck i (by omega) p hp hv hd).trans (Weed64264.solution p n hp)
    · simp [Nat.factorization_eq_zero_of_not_dvd hd]

theorem parent_iff_child : Parent ↔ Child := by
  constructor
  · intro h
    exact Erdos396.Population727.frozen_H2_iff_727.mpr (original_of_parent h)
  · exact OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R2.main OMA.solution

theorem parent_iff_original : Parent ↔ (type_of% @Erdos727.erdos_727) :=
  parent_iff_child.trans Erdos396.Population727.frozen_H2_iff_727
end Erdos396.AlignedParent

#print axioms Erdos396.AlignedParent.seeds_of_parent
#print axioms Erdos396.AlignedParent.parent_iff_child
#print axioms Erdos396.AlignedParent.parent_iff_original
