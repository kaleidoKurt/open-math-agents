import SmallEvenOmega
import OddCoreOmegaExact
import CoreSizeCriterion

/-! Absolute multiplicity control for the odd part of the binary exponent.
The large 2-adic regime is precisely @ubuwaits's `two_count_of_perfect`.
The remaining powers of two are covered by `small_even` and the exact odd
exponent theorem. These statements give an unconditional finiteness criterion
for the literal original problem using only prime sizes, the 2-adic scale
of the binary exponent and the size of the repeated odd core. -/
namespace CoreAllExponents
open CorePair CoreSizeCriterion

/-- For any binary exponent, its odd part has at most twice as many prime
factors (with multiplicity) as the repeated odd core, plus two. -/
theorem count {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (ordCompl[2] (n.factorization 2)).primeFactorsList.length≤2*(core n).primeFactorsList.length+2 := by
  let a := n.factorization 2
  have pos : 0<a := by
    by_contra! no
    have z : n.factorization 2=0 := by dsimp [a] at no;omega
    rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn (by omega) with rfl|rfl|rfl
    all_goals revert z;decide +kernel
  let v := a.factorization 2
  let h := 2^v
  let b := ordCompl[2] a
  have eq : n.factorization 2=h*b := (Nat.ordProj_mul_ordCompl_eq_self a 2).symm
  have ob : Odd b := Nat.odd_iff.mpr (by have := Nat.not_dvd_ordCompl Nat.prime_two pos.ne';dsimp [b];omega)
  change b.primeFactorsList.length≤2*(core n).primeFactorsList.length+2
  by_cases high : 16≤h
  · have cap := Sparse1052.OddResidue.two_count_of_perfect hn (h:=h) (v:=v) rfl high ob eq
    change b.primeFactorsList.length ≤ 2*((core n).primeFactorsList.length-_) at cap
    omega
  have small : v<4 := by
    by_contra! lo
    exact high (Nat.pow_le_pow_right (by decide : 0<2) lo : 2^4≤2^v)
  by_cases zv : v=0
  · have one : h=1 := by simp [h,zv]
    rw [one,one_mul] at eq
    have cap := OddCoreOmega.exact_odd_exponent_bound hn (eq ▸ ob)
    change (n.factorization 2).primeFactorsList.length≤(core n).primeFactorsList.length at cap
    rw [eq] at cap
    omega
  have hh : h=2 ∨ h=4 ∨ h=8 := by
    have cases : v=1 ∨ v=2 ∨ v=3 := by omega
    rcases cases with hv|hv|hv <;> norm_num [h,hv]
  have cap := SmallEvenOmega.small_even hn hh ob eq
  change b.primeFactorsList.length≤2*((core n).primeFactorsList.length-_)+2 at cap
  omega

/-- Compare the aggregate multiplicity bound with the earlier divisor-count
result of @AlfredMelson, official event PR 52600. -/
theorem divisor_count {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (ordCompl[2] (n.factorization 2)).divisors.card≤2^(2*(core n).primeFactorsList.length+2) := by
  let b := ordCompl[2] (n.factorization 2)
  by_cases zero : b=0
  · change b.divisors.card≤_
    simp [zero]
  calc
    b.divisors.card = ∏p∈b.primeFactors,(b.factorization p+1) := Nat.card_divisors zero
    _ ≤ ∏p∈b.primeFactors,2^(b.factorization p) := Finset.prod_le_prod' (fun p _=>Nat.lt_two_pow_self)
    _ = 2^b.primeFactorsList.length := by
      rw [Finset.prod_pow_eq_pow_sum,←ArithmeticFunction.cardFactors_apply,ArithmeticFunction.cardFactors_eq_sum_factorization]
      rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide : 0<2) (count hn)

theorem fixed_iff (c : ℕ) : (numbers c).Finite ↔ exponent_bounds c := by
  apply CoreSizeCriterion.fixed_iff c (2*c.primeFactorsList.length+2)
  intro n hn
  exact hn.2 ▸ count hn.1

/-- The literal finiteness conjecture is equivalent to bounding the core and,
at each fixed core, bounding the 2-adic valuation and the odd prime divisors
of the exponent of 2. No assumed bound on their multiplicities occurs here. -/
theorem root_iff : (type_of% @_root_.Erdos1052.erdos_1052) ↔
    (∃B : ℕ,∀n,Erdos1052.IsUnitaryPerfect n → core n≤B) ∧ (∀c,exponent_bounds c) := by
  apply CoreSizeCriterion.root_iff (fun c=>2*c.primeFactorsList.length+2)
  intro c n hn
  exact hn.2 ▸ count hn.1

end CoreAllExponents
#print axioms CoreAllExponents.count
#print axioms CoreAllExponents.divisor_count
#print axioms CoreAllExponents.fixed_iff
#print axioms CoreAllExponents.root_iff
