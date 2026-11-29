import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1

/-! The width-18 target and the seeded large-prime assertion are the actual
registered propositions. The anchor `a` has window `a+1,…,a+L`. -/

namespace Erdos396.Seeded
open Finset
open scoped Classical

abbrev SeededH2 := OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1.H2
abbrev Width18 := OMA.R_Erdos396_erdos_396_R1_H2_R1.H2
def Witness (L : ℕ) : Prop := ∃ n : ℕ, n.descFactorial L ∣ n.centralBinom
def Large (L a : ℕ) : Prop := ∀ p : ℕ, p.Prime → 2*L < p →
  2 * ((a+L).descFactorial L).factorization p ≤ a.centralBinom.factorization p
def Upper (P : ℕ → Prop) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ M : ℕ, ∃ N ≥ M, N ≤ d * ((range N).filter P).card

theorem registered_seeded_form :
    SeededH2 ↔ ∀ k : ℕ, 17 ≤ k → Witness (k+1) → Upper (Large (k+2)) := Iff.rfl

theorem registered_width18_form : Width18 ↔ Witness 18 := Iff.rfl

/-- Truncation holds for all natural widths, even when a falling factorial
vanishes. Divisibility of the positive binomial coefficient rules out a
vanishing witness and gives the endpoint bound. -/
theorem truncate_at {L K n : ℕ} (hLK : L ≤ K) (hw : n.descFactorial K ∣ n.centralBinom) :
    K ≤ n ∧ n.descFactorial L ∣ n.centralBinom := by
  refine ⟨Nat.descFactorial_pos.mp (Nat.pos_of_dvd_of_pos hw (Nat.centralBinom_pos n)), ?_⟩
  apply dvd_trans _ hw
  rw [← Nat.descFactorial_mul_descFactorial (n := n) hLK]
  exact dvd_mul_left _ _

theorem witness_truncate {L K : ℕ} (hLK : L ≤ K) (hw : Witness K) : Witness L := by
  obtain ⟨n, hn⟩ := hw
  exact ⟨n, (truncate_at hLK hn).2⟩

theorem no_width18_implies_H2 (h : ¬ Width18) : SeededH2 := by
  intro k hk hw
  exact (h (witness_truncate (by omega : 18 ≤ k+1) hw)).elim

theorem not_H2_implies_width18 (h : ¬ SeededH2) : Width18 := by
  by_contra hn
  exact h (no_width18_implies_H2 hn)

/-- The failed instance identifies the longer seed as well as its endpoint. -/
theorem not_H2_iff_failed_width : ¬ SeededH2 ↔ ∃ k ≥ 17, ∃ n ≥ k+1,
    n.descFactorial (k+1) ∣ n.centralBinom ∧ ¬ Upper (Large (k+2)) := by
  classical
  constructor
  · intro hf
    by_contra! he
    apply hf
    intro k hk hw
    obtain ⟨n, hn⟩ := hw
    exact he k hk n (truncate_at (le_refl _) hn).1 hn
  · rintro ⟨k, hk, n, _, hn, hf⟩ h
    exact hf (h k hk ⟨n, hn⟩)

/-- Pure logical part of the dichotomy. The pass from positive density to an
ordinary witness is supplied without hypotheses in `SeededEquivalence.lean`. -/
theorem dichotomy_of_density_to_witness
    (bridge : ∀ L ≥ 19, Upper (Large L) → Witness L) :
    SeededH2 ↔ ¬ Width18 ∨ ∀ L ≥ 19, Upper (Large L) := by
  classical
  constructor
  · intro h
    by_cases hw : Width18
    · right
      have seeds : ∀ k ≥ 17, Witness (k+1) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => exact hw
        | succ k hk ih => exact bridge (k+2) (by omega) (h k hk ih)
      intro L hL
      have hk : 17 ≤ L-2 := by omega
      have hlarge := registered_seeded_form.mp h (L-2) hk (seeds (L-2) hk)
      simpa only [Nat.sub_add_cancel (by omega : 2 ≤ L)] using hlarge
    · exact Or.inl hw
  · rintro (h | h)
    · exact no_width18_implies_H2 h
    · exact fun k hk _ => h (k+2) (by omega)

end Erdos396.Seeded

#print axioms Erdos396.Seeded.not_H2_implies_width18
#print axioms Erdos396.Seeded.not_H2_iff_failed_width
#print axioms Erdos396.Seeded.dichotomy_of_density_to_witness
