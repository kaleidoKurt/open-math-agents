import ProgressionCriterion
import PrimeWidth
import SalofeNamed

/-! A seeded progression population can be converted to the original #727
without using either the proposed new extraction child or the endpoint child. -/
namespace Erdos396.Population727
open Finset Erdos396.Progression

def period (M : ℕ) : ℕ :=
  ∏ p ∈ Nat.primesLE (M - 1), p ^ (2 * Nat.log p (M - 1) + 1)

def seed (k : ℕ) : Prop := ∃ n : ℕ, n.descFactorial (k+1) ∣ n.centralBinom

theorem period_pos (M : ℕ) : 0 < period M :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.mem_primesLE.mp hp).2.pos _

theorem width_le_period {M : ℕ} (hM : 3 ≤ M) : M ≤ period M := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (M-1)
  have h₁ : M ≤ 2^(Nat.log 2 (M-1)+1) := by omega
  have h₂ : 2^(Nat.log 2 (M-1)+1) ≤ 2^(2*Nat.log 2 (M-1)+1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hm : 2 ∈ Nat.primesLE (M-1) := Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩
  have hd := Finset.dvd_prod_of_mem (fun p => p^(2*Nat.log p (M-1)+1)) hm
  exact h₁.trans (h₂.trans (Nat.le_of_dvd (period_pos M) hd))

def Population (R : ℕ → ℕ) : Prop := ∀ k : ℕ, 17 ≤ k → seed k →
  ∃ M a d : ℕ, (2*M).primeCounting < M / R k ∧ 0 < d ∧
    ∀ i < period M, Descending M (a+d*i)

private theorem supplies (R : ℕ → ℕ) (hR : ∀ k ≥ 17, k + 2 ≤ R k)
    (h : Population R) (k : ℕ) (hk : 17 ≤ k) (hs : seed k) :
    ∃ M a d : ℕ, k + 2 ≤ M ∧ 0 < d ∧ ∀ i < period M, Descending M (a+d*i) := by
  obtain ⟨M,a,d,hπ,hd,ha⟩ := h k hk hs
  have hq : 0 < M / R k := (Nat.zero_le _).trans_lt hπ
  have hRM := (Nat.div_pos_iff.mp hq).2
  exact ⟨M,a,d,(hR k hk).trans hRM,hd,ha⟩

/-- The first term of each supplied progression alone propagates the seeds. -/
theorem all_seeds (R : ℕ → ℕ) (hR : ∀ k ≥ 17, k + 2 ≤ R k)
    (h : Population R) : ∀ k ≥ 17, seed k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact Salofe58665.width18
  | succ k hk ih =>
    obtain ⟨M,a,d,hM,_,ha⟩ := supplies R hR h k hk ih
    have hfirst := descending_mono hM (ha 0 (period_pos M))
    exact ⟨a, by simpa using hfirst.2⟩

theorem population_iff_727 (R : ℕ → ℕ) (hR : ∀ k ≥ 17, k + 2 ≤ R k) :
    Population R ↔ (type_of% @Erdos727.erdos_727) := by
  constructor
  · intro h
    apply erdos727_iff_descending_progressions.mpr
    intro K
    refine ⟨K,le_rfl,?_⟩
    intro H
    let k := K + H + 17
    have hk : 17 ≤ k := by dsimp [k]; omega
    obtain ⟨M,a,d,hM,hd,ha⟩ := supplies R hR h k hk (all_seeds R hR h k hk)
    have hKM : K ≤ M := by dsimp [k] at hM; omega
    have hHM : H ≤ M := by dsimp [k] at hM; omega
    have hMQ := width_le_period (by omega : 3 ≤ M)
    exact ⟨a,d,hd,fun i hi => descending_mono hKM (ha i (hi.trans_le (hHM.trans hMQ)))⟩
  · intro h k hk _
    obtain ⟨M,_,_,hπ⟩ := exists_width (R k) (by have := hR k hk; omega)
    obtain ⟨W,hWM,hW⟩ := progressions_of_erdos727 h M
    obtain ⟨a,d,hd,ha⟩ := hW (period M)
    exact ⟨M,a,d,hπ,hd,fun i hi => descending_mono hWM (ha i hi)⟩

def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k → (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    let L := k + 2
    let D := L.factorial * ∏ p ∈ (Finset.Ioc (L / 2) L).filter Nat.Prime, p
    ∃ M a d : ℕ, (2 * M).primeCounting < M / (D + L) ∧ 0 < d ∧
      ∀ i < (∏ p ∈ Nat.primesLE (M - 1), p ^ (2 * Nat.log p (M - 1) + 1)),
        M ≤ a + d * i ∧ (a + d * i).descFactorial M ∣ (a + d * i).centralBinom

/-- Exact frozen progression-population child, with its two let-bound moduli. -/
theorem frozen_H2_iff_727 : H2 ↔ (type_of% @Erdos727.erdos_727) := by
  let R (k : ℕ) := (k+2).factorial *
    (∏ p ∈ (Finset.Ioc ((k+2)/2) (k+2)).filter Nat.Prime, p) + (k+2)
  exact population_iff_727 R (fun k _ => Nat.le_add_left (k+2) _)

end Erdos396.Population727

#print axioms Erdos396.Population727.all_seeds
#print axioms Erdos396.Population727.population_iff_727

#print axioms Erdos396.Population727.frozen_H2_iff_727
