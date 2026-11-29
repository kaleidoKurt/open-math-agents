import VariableCoreComponents
import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3

/-! Fourfold shifts among the ordinary prime divisors of a unitary perfect number.
The argument uses @ubuwaits's registered prime-by-prime demand budget in R2.H2.R3
and the canonical odd components from R2. -/

namespace DistinctModFour
open VariableCoreComponents CorePair ArithmeticFunction

abbrev part (q : ℕ) := ordCompl[2] (1 + q)

def donors (n : ℕ) : Finset ℕ :=
  (simple n).filter (fun q => ¬(1 + q).Coprime (core n))

def fourEdges (n : ℕ) : Finset ℕ :=
  (simple n).filter (fun q => part q ∈ simple n ∧ 1 + q = 4 * part q)

private theorem core_ne_zero (n : ℕ) : core n ≠ 0 :=
  OMA.R_Erdos1052_erdos_1052_R2.ppart_ne_zero
    (S := bases n) (n := n) (Finset.filter_subset ..)

private theorem budget {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime) :
    ((simple n).filter (fun q => p ∣ part q)).card ≤
      (core n).factorization p + (if p ∈ simple n then 1 else 0) :=
  OMA.R_Erdos1052_erdos_1052_R2_H2_R3.demand_budget (core_ne_zero n)
    (fun _ h => (mem_simple.mp h).1)
    (fun q _ => (Nat.ordCompl_pos 2 (by omega : 1 + q ≠ 0)).ne')
    (simple_odd_demand_dvd hn) hp

private theorem three_or {p q : ℕ} (pp : p.Prime) (pq : q.Prime) (shift : 1 + q = 4 * p) :
    p = 3 ∨ 3 ∣ 1 + p := by
  by_cases dp : 3 ∣ p
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp dp).symm
  · right
    have dq : ¬3 ∣ q := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pq).mp h
      have := pp.two_le
      omega
    have split := Nat.mod_add_div p 3
    have rem := Nat.mod_lt p (by decide : 0 < 3)
    by_cases h : p % 3 = 1
    · exact (dq ⟨4 * (p / 3) + 1, by omega⟩).elim
    · exact ⟨p / 3 + 1, by omega⟩

private theorem pred_inj {n : ℕ} : Set.InjOn part (fourEdges n : Set ℕ) := by
  intro x hx y hy eq
  have ex := (Finset.mem_filter.mp hx).2.2
  have ey := (Finset.mem_filter.mp hy).2.2
  omega

/-- When 3 divides the repeated core, every fourfold predecessor contributes
to the donor count. Otherwise there are at most two fourfold edges. -/
theorem four_step_bound_cases {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (3 ∣ core n → (fourEdges n).card ≤ (donors n).card) ∧
    (¬3 ∣ core n → (fourEdges n).card ≤ 2) := by
  have target {q : ℕ} (h : q ∈ fourEdges n) :
      part q ∈ simple n ∧ (part q = 3 ∨ 3 ∣ 1 + part q) := by
    obtain ⟨m,mp,shift⟩ := Finset.mem_filter.mp h
    exact ⟨mp, three_or (mem_simple.mp mp).1 (mem_simple.mp m).1 shift⟩
  constructor
  · intro dc
    apply Finset.card_le_card_of_injOn part _ pred_inj
    intro q hq
    obtain ⟨m,eq | d⟩ := target hq
    · exact (simple_avoids_core n _ m (eq ▸ dc)).elim
    · exact Finset.mem_filter.mpr ⟨m, Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨3, Nat.prime_three, d, dc⟩⟩
  · intro dc
    let T := (simple n).filter (fun p => 3 ∣ part p)
    have hT := budget hn Nat.prime_three
    rw [Nat.factorization_eq_zero_of_not_dvd dc, zero_add] at hT
    have one : T.card ≤ 1 := by
      change T.card ≤ _ at hT
      split_ifs at hT <;> omega
    have inj : (fourEdges n).card ≤ (insert 3 T).card := by
      apply Finset.card_le_card_of_injOn part _ pred_inj
      intro q hq
      obtain ⟨m,eq | d⟩ := target hq
      · exact Finset.mem_insert.mpr (Or.inl eq)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨m, Nat.dvd_ordCompl_of_dvd_not_dvd d (by decide : ¬2 ∣ 3)⟩))
    have := Finset.card_insert_le 3 T
    omega

theorem four_step_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (fourEdges n).card ≤ (donors n).card + 2 := by
  obtain ⟨yes, no⟩ := four_step_bound_cases hn
  by_cases h : 3 ∣ core n
  · have := yes h; omega
  · have := no h; omega

/-- Each distinct simple prime donating to the repeated core spends at least
one of its prime factors, counted with multiplicity. -/
theorem donors_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (donors n).card ≤ cardFactors (core n) := by
  let T (p : ℕ) := (simple n).filter (fun q => p ∣ part q)
  have co : Odd (core n) := (OMA.R_Erdos1052_erdos_1052_R2.decompose hn).1
  have cover : donors n ⊆ (core n).primeFactors.biUnion T := by
    intro q hq
    obtain ⟨m,h⟩ := Finset.mem_filter.mp hq
    obtain ⟨p,pr,dp,dc⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have odd : ¬2 ∣ p := by
      intro d
      have := d.trans dc
      obtain ⟨t,ht⟩ := co
      omega
    exact Finset.mem_biUnion.mpr
      ⟨p,Nat.mem_primeFactors.mpr ⟨pr,dc,core_ne_zero n⟩,
        Finset.mem_filter.mpr ⟨m,Nat.dvd_ordCompl_of_dvd_not_dvd dp odd⟩⟩
  have each (p : ℕ) (hp : p ∈ (core n).primeFactors) :
      (T p).card ≤ (core n).factorization p := by
    have h := budget hn (Nat.prime_of_mem_primeFactors hp)
    have outside : p ∉ simple n := fun m => simple_avoids_core n p m (Nat.dvd_of_mem_primeFactors hp)
    simpa [T, outside] using h
  calc
    (donors n).card ≤ ((core n).primeFactors.biUnion T).card := Finset.card_le_card cover
    _ ≤ ∑ p ∈ (core n).primeFactors, (T p).card := Finset.card_biUnion_le
    _ ≤ ∑ p ∈ (core n).primeFactors, (core n).factorization p := Finset.sum_le_sum each
    _ = cardFactors (core n) := by
      rw [cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]

end DistinctModFour
