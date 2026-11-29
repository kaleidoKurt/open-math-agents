import SourceTerminalBalance
import Mathlib.NumberTheory.LucasLehmer

/-! # A square bound for the number of simple Mersenne primes

The dyadic budget comes from @ubuwaits's registered component decomposition
and @adammcarter's unitary divisor formula. The Mersenne exponent spacing
also enters the reciprocal-weight estimate of registered proof #52600.
Here an additive count includes the exceptional exponent 2 and all simple
Mersenne primes, without any fixed-core hypothesis. -/

namespace MersenneSquareBudget
open SourceTerminalBalance VariableCoreComponents

/-- The least possible sum of distinct prime exponents is at least
2 + 3 + 5 + ... + (2t-1), for a nonempty set of size t. -/
private theorem prime_sum (s : Finset ℕ) (pr : ∀ x ∈ s, Nat.Prime x) (non : s.Nonempty) :
    s.card ^ 2 + 1 ≤ ∑ x ∈ s, x := by
  induction s using Finset.induction_on_max with
  | empty => simp at non
  | insert p s above ih =>
    have pp := pr p (Finset.mem_insert_self ..)
    have ps (x) (hx : x ∈ s) := pr x (Finset.mem_insert_of_mem hx)
    have out : p ∉ s := fun hp => (lt_irrefl p) (above p hp)
    rw [Finset.card_insert_of_notMem out, Finset.sum_insert out]
    rcases s.eq_empty_or_nonempty with rfl|ne
    · simpa using pp.two_le
    obtain ⟨r,hr⟩ := ne
    have low := (ps r hr).two_le
    have high := above r hr
    have po := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
    have form (x : ℕ) (hx : x ∈ s) : x = 2 ∨ (3 ≤ x ∧ x%2 = 1) := by
      by_cases e : x = 2
      · exact Or.inl e
      have b := (ps x hx).two_le
      exact Or.inr ⟨by omega, Nat.odd_iff.mp ((ps x hx).odd_of_ne_two e)⟩
    have count := Finset.card_le_card_of_injOn (s:=s) (t:=Finset.range ((p-1)/2))
      (fun x : ℕ => (x-1)/2)
      (by
        intro x hx
        apply Finset.mem_range.mpr
        change (x-1)/2 < (p-1)/2
        have lim := above x hx
        rcases form x hx with he|⟨hl,ho⟩ <;> omega)
      (by
        intro x hx y hy eq
        change (x-1)/2 = (y-1)/2 at eq
        rcases form x hx with he|⟨hl,ho⟩ <;> rcases form y hy with hf|⟨hm,hv⟩ <;> omega)
    rw [Finset.card_range] at count
    have next : 2*s.card+1 ≤ p := by omega
    have prev := ih ps ⟨r,hr⟩
    nlinarith

/-- For any actual unitary perfect n, its number of simple Mersenne terminals
has square at most the binary exponent of n. -/
theorem square_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (terminals n)^2 ≤ n.factorization 2 := by
  let T := (simple n).filter (fun q => part q = 1)
  let k (q : ℕ) := (1+q).factorization 2
  change T.card ^ 2 ≤ _
  have sub : T ⊆ vertices n := (Finset.filter_subset ..).trans Finset.subset_union_left
  have power (q : ℕ) (hq : q ∈ T) : 2^k q = 1+q := by
    have e : 2^k q * part q = 1+q := Nat.ordProj_mul_ordCompl_eq_self _ _
    simpa only [(Finset.mem_filter.mp hq).2, mul_one] using e
  have inj : Set.InjOn k (T : Set ℕ) := by
    intro q hq r hr eq
    have hp := power q hq
    rw [eq, power r hr] at hp
    omega
  have all : (2:ℕ)^(∑ q ∈ T, k q) ∣ 2*n := by
    have e : (2:ℕ)^(∑ q ∈ T, k q) = ∏ q ∈ T, (1+q) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl power
    rw [e, ← (component_products hn).2]
    exact dvd_mul_of_dvd_right (Finset.prod_dvd_prod_of_subset _ _ (fun q => 1+q) sub) _
  have budget := (Nat.prime_two.pow_dvd_iff_le_factorization
    (mul_ne_zero (by decide : (2:ℕ)≠0) hn.2.ne')).mp all
  rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_eq_same] at budget
  rcases T.eq_empty_or_nonempty with zero|non
  · simp [zero]
  have bound := prime_sum (T.image k) (by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    apply Nat.Prime.of_mersenne
    have eq : mersenne (k q) = q := by unfold mersenne; rw [power q hq]; omega
    rw [eq]
    exact (mem_simple.mp (Finset.mem_filter.mp hq).1).1) (non.image k)
  rw [Finset.card_image_of_injOn inj, Finset.sum_image inj] at bound
  omega

#print axioms square_le
end MersenneSquareBudget
