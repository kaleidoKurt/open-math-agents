import SourceTerminalBalance

/-!
# Prime factors supplied by a cubic odd core

The source balance counts odd prime factors with multiplicity in the binary
row and in all full odd components. It builds on @ubuwaits's decomposition,
odd-part product and Mersenne terminal counts, and on @adammcarter's unitary
divisor formula. Their registered fixed-core valuation and graph argument is
at https://github.com/lefttosolve2/open-math-agents/blob/fade6238070db1e1b0de55caafac31cde3007464/reductions/Erdos1052.erdos_1052.R2.H2.R3.lean.

Here the repeated odd core is a single prime cube. Its shifted prime power
is coprime to the core, and the positive binary row uses at least one unit
of the source balance. Mersenne terminals here include the prime three.
-/

namespace CubicMersenneWidth

open VariableCoreComponents SourceTerminalBalance ArithmeticFunction

def sevenSources (p : ℕ) := (1 + p ^ 3).primeFactors.filter (fun r => r % 8 = 7)

private theorem cube_marked {n p : ℕ} (pp : p.Prime) (hc : CorePair.core n = p ^ 3) :
    p ^ 3 ∈ marked n := by
  have one : (marked n).card = 1 := by
    rw [marked_card, hc, Nat.primeFactors_prime_pow (by decide) pp, Finset.card_singleton]
  obtain ⟨x, eq⟩ := Finset.card_eq_one.mp one
  have val : x = p ^ 3 := by simpa only [eq, Finset.prod_singleton, hc] using marked_product n
  simp [eq, val]

private theorem binary_positive {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    0 < h (2 ^ n.factorization 2) := by
  have pos : 0 < n.factorization 2 := by
    by_contra! zero
    rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn (by omega) with rfl | rfl | rfl
    all_goals revert zero; decide +kernel
  have even := dvd_pow_self 2 pos.ne'
  have odd : ¬2 ∣ 1 + 2 ^ n.factorization 2 := by omega
  have nonzero : 0 < 2 ^ n.factorization 2 := by positivity
  change 0 < cardFactors (ordCompl[2] (1 + 2 ^ n.factorization 2))
  rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (.inr odd)]
  exact cardFactors_pos_iff_one_lt.mpr (by omega)

/-- All odd prime factors of the cubic successor, counted with multiplicity,
use at most two units in addition to the simple Mersenne terminals. -/
theorem cubic_omega {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pp : p.Prime)
    (hc : CorePair.core n = p ^ 3) :
    cardFactors (ordCompl[2] (1 + p ^ 3)) ≤ 2 + terminals n := by
  have supply := binary_add_marked_le hn (cube_marked pp hc)
  rw [hc, cardFactors_apply_prime_pow pp] at supply
  have binary := binary_positive hn
  change h (p ^ 3) ≤ _
  omega

/-- The whole odd part divides the squarefree product of the simple primes of n. -/
theorem oddpart_dvd_simple {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pp : p.Prime)
    (hc : CorePair.core n = p ^ 3) :
    part (p ^ 3) ∣ ∏ r ∈ simple n, r := by
  have row := Finset.dvd_prod_of_mem part (cube_marked pp hc)
  have whole := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right row (part (2 ^ n.factorization 2)))
    (∏ q ∈ simple n, part q)
  rw [product hn] at whole
  have cop : (part (p ^ 3)).Coprime (CorePair.core n) := by
    rw [hc]
    exact Nat.Coprime.coprime_dvd_left (Nat.ordCompl_dvd _ 2)
      (Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _))
  exact cop.dvd_of_dvd_mul_left whole

private theorem odd_sources_sub (p : ℕ) :
    (1 + p ^ 3).primeFactors.erase 2 ⊆ (part (p ^ 3)).primeFactors := by
  intro r hr
  obtain ⟨not_two, member⟩ := Finset.mem_erase.mp hr
  have prime := Nat.prime_of_mem_primeFactors member
  have odd : ¬2 ∣ r := fun d => not_two ((Nat.prime_dvd_prime_iff_eq Nat.prime_two prime).mp d).symm
  exact Nat.mem_primeFactors.mpr ⟨prime,
    Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.dvd_of_mem_primeFactors member) odd,
    (Nat.ordCompl_pos 2 (by omega : 1 + p ^ 3 ≠ 0)).ne'⟩

/-- Each odd prime supplied by the cubic shift occurs as a simple component. -/
theorem odd_sources_simple {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pp : p.Prime)
    (hc : CorePair.core n = p ^ 3) :
    (1 + p ^ 3).primeFactors.erase 2 ⊆ simple n := by
  intro r hr
  have m := odd_sources_sub p hr
  have prime := Nat.prime_of_mem_primeFactors m
  have dvd := (Nat.dvd_of_mem_primeFactors m).trans (oddpart_dvd_simple hn pp hc)
  obtain ⟨q, sq, dr⟩ := (prime.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp dvd
  rwa [(Nat.prime_dvd_prime_iff_eq prime (mem_simple.mp sq).1).mp dr]

theorem odd_sources_le {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pp : p.Prime)
    (hc : CorePair.core n = p ^ 3) :
    ((1 + p ^ 3).primeFactors.erase 2).card ≤ 2 + terminals n := by
  have nd : (part (p ^ 3)).primeFactors.card ≤ cardFactors (part (p ^ 3)) :=
    List.toFinset_card_le _
  exact ((Finset.card_le_card (odd_sources_sub p)).trans nd).trans (cubic_omega hn pp hc)

/-- In particular, the number of distinct prime sources seven modulo eight
in the cubic shift is bounded by two plus the number of simple Mersenne divisors. -/
theorem seven_le {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pp : p.Prime)
    (hc : CorePair.core n = p ^ 3) :
    (sevenSources p).card ≤ 2 + terminals n := by
  apply le_trans _ (odd_sources_le hn pp hc)
  apply Finset.card_le_card
  intro r hr
  obtain ⟨prime, residue⟩ := Finset.mem_filter.mp hr
  exact Finset.mem_erase.mpr ⟨by omega, prime⟩

theorem infinite_mersenne_of_unbounded
    (unbounded : ∀ B : ℕ, ∃ n p : ℕ, Erdos1052.IsUnitaryPerfect n ∧ p.Prime ∧
        CorePair.core n = p ^ 3 ∧ B < (sevenSources p).card) :
    {r : ℕ | r.Prime ∧ ∃ k : ℕ, r + 1 = 2 ^ k}.Infinite := by
  classical
  intro finite
  obtain ⟨n, p, perfect, prime, core, large⟩ := unbounded (2 + finite.toFinset.card)
  have terminal_count : terminals n ≤ finite.toFinset.card := by
    apply Finset.card_le_card
    intro r hr
    obtain ⟨simple_prime, unit⟩ := Finset.mem_filter.mp hr
    apply finite.mem_toFinset.mpr
    refine ⟨(mem_simple.mp simple_prime).1, (1 + r).factorization 2, ?_⟩
    have val : 2 ^ (1 + r).factorization 2 * part r = 1 + r := Nat.ordProj_mul_ordCompl_eq_self _ _
    rw [unit, mul_one] at val
    omega
  have width := seven_le perfect prime core
  omega

/-- Two consecutive prime rows contribute zero splitting excess. Both
vertices are seven modulo eight and are absent from the cubic source 28.
This is an example of prime rows, with no hypothesis of unitary perfection. -/
theorem unary_rows :
    Nat.Prime 31 ∧ Nat.Prime 991 ∧ Nat.Prime 7927 ∧
    991 % 8 = 7 ∧ 7927 % 8 = 7 ∧ 1 + 991 = 32 * 31 ∧ 1 + 7927 = 8 * 991 ∧
    h 991 = 1 ∧ h 7927 = 1 ∧ ¬991 ∣ 1 + 3 ^ 3 ∧ ¬7927 ∣ 1 + 3 ^ 3 := by
  have prime31 : Nat.Prime 31 := by norm_num
  have prime991 : Nat.Prime 991 := by norm_num
  have row (q r k : ℕ) (eq : 1 + q = 2 ^ k * r) (odd : ¬2 ∣ r) (prime : r.Prime) :
      h q = 1 := by
    change cardFactors (ordCompl[2] (1 + q)) = 1
    rw [eq, Nat.ordCompl_self_pow_mul _ _ Nat.prime_two,
      (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (.inr odd),
      cardFactors_apply_prime prime]
  exact ⟨prime31, prime991, by norm_num, by decide, by decide, by decide, by decide,
    row 991 31 5 (by decide) (by decide) prime31,
    row 7927 991 3 (by decide) (by decide) prime991, by decide, by decide⟩

end CubicMersenneWidth

#print axioms CubicMersenneWidth.cubic_omega
#print axioms CubicMersenneWidth.oddpart_dvd_simple
#print axioms CubicMersenneWidth.odd_sources_simple
#print axioms CubicMersenneWidth.odd_sources_le
#print axioms CubicMersenneWidth.seven_le
#print axioms CubicMersenneWidth.infinite_mersenne_of_unbounded
#print axioms CubicMersenneWidth.unary_rows
