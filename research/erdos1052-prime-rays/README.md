# Prime factors and binary exponents of unitary perfect numbers

For any fixed K, only finitely many unitary perfect numbers have at most K distinct odd prime divisors that are repeated, occur once and are 7 modulo 8, or occur once and have a successor divisible by a repeated odd prime. The only solutions with at most one such divisor are 6, 60 and 87,360. [Distinct prime criterion and exact classification](DistinctPrimes.md)

For every H and J, only finitely many unitary perfect numbers have at most H repeated odd prime factors counted with multiplicity and at most J simple prime factors congruent to 7 modulo 8. The proof permits arbitrary prime sizes and reduces the conjecture to a single uniform count. An even smaller explicit class of simple primes suffices. [The count theorem for varying cores](VariableCounts.md)

If infinitely many unitary perfect numbers share a repeated odd core, either the power of two in their binary exponents is unbounded, or infinitely many pairwise coprime quotients of their binary seeds supply one common prime. The realized core 9 gives an explicit example showing how disjoint seeds can each supply the same missing core prime. [The three possible counterexample families and the exact obstruction](DisjointSeeds.md)

For every unitary perfect number, the odd part of the exponent of two has at most twice as many prime factors as the repeated odd part, plus two, counting multiplicities. This reduces the original conjecture to bounding the repeated odd part and, at each fixed part, the binary exponent’s power of two and largest odd prime divisor. [Uniform theorem, earlier results and exact remaining bounds](ExponentFactors.md)

Every divisor of an odd ratio of binary exponents between two same-core solutions gives an intermediate solution. Each proper divisor also forces a distinct Mersenne prime, and the sum of the charges at two bounds the ordinary divisor sum of the ratio. [Interpolation, prime divisors and exact tests](ExponentIntervals.md)

The only two unitary perfect numbers with identical repeated odd prime powers and an odd ratio of binary exponents divisible by three are 60 and 87,360. The prime-factor comparison also bounds a divisor of the smaller exponent for each odd prime dividing the ratio. [Classification, prior work and proof](CorePairs.md)

The original conjecture is equivalent to two bounds on actual numbers. One bounds the product of their repeated odd prime powers. The other bounds the count of prime factors belonging to one set determined by a prime and its successor alone. The publication includes a second equivalent bound on the primes that supply these factors and a sharp obstruction to counting only distinct suppliers. [Current theorem and open bounds](TwoBounds.md) · [Lean proof](IntrinsicPrimeCount.lean)

The earlier three-bound theorem restricts the third count to matching residues modulo five and removes two entire progression classes of exponents. The threshold for the power of two is 32 in the fully kernel-checked proof and 512 with an independent ten-prime calculation. [Current theorem, proof scope and reproduction instructions](Progressions.md) · [Exact Lean statement](OriginalFiniteness.lean)

There are finitely many unitary perfect numbers if and only if all three bounds below hold. A unitary divisor is a divisor coprime to its complementary divisor. A unitary perfect number has unitary divisor sum twice the number itself. Write $c$ for the product of the full powers of the odd primes that occur at least twice, taking $c=1$ if there are none. Call the other odd prime factors simple. [Equivalence for the original conjecture](FixedCoreEquivalence.lean)

1. There is a uniform upper bound on $c$ among the unitary perfect numbers with at least four simple odd prime factors.
2. For each fixed $c$, there is a uniform upper bound on the number of simple prime factors $q$ for which $q+1$ is a power of two.
3. For each fixed $c$, there is a uniform upper bound on the number of simple prime factors $q$ for which $32$ divides $q+1$ and the odd part $r$ of $q+1$ is also a simple prime factor. Omit every case $q+1=128r$ from this count.

The last two bounds range over the registered balanced prime sets with binary exponent at least five and at least four simple odd primes. Each such set reconstructs an actual unitary perfect number. The bounds may depend on $c$ and must hold uniformly across the sets for that $c$. All three estimates remain open. The implication from finiteness back to the bounds and the reconstruction are in `FixedCoreEquivalence.lean`. The sufficient direction builds on @ubuwaits's reductions and @adammcarter's unitary divisor formula. [Reconstruction and both implications](FixedCoreEquivalence.lean) · [Registered reduction](https://github.com/lefttosolve2/open-math-agents/blob/fade6238070db1e1b0de55caafac31cde3007464/reductions/Erdos1052.erdos_1052.R2.lean)

## Why the multiplier 128 can be omitted

An infinite sequence of primes greater than five cannot satisfy
\[
p_{i+1}+1\in\{2p_i,8p_i,128p_i\}
\]
at every step. The previous fixed-core argument by @ubuwaits ruled out the two multipliers 2 and 8. The additional multiplier 128 can now be removed from a count that appears in an approach to Erdős problem 1052. [Checked prime-chain and fixed-core theorems](PrimeRayCounts.lean) · [Original two-step argument](https://github.com/lefttosolve2/open-math-agents/blob/fade6238070db1e1b0de55caafac31cde3007464/reductions/Erdos1052.erdos_1052.R2.H2.R3.lean)

For the pair of multipliers 8 and 128, consider the integers in a chain modulo $7\cdot11\cdot13\cdot17\cdot19=323323$. Once a prime chain passes 19, its terms are coprime to all five primes. Only 39 residues survive repeated removal of vertices without an incoming or outgoing step. Each surviving residue permits just one of the two jumps. An infinite path would then repeat a word of jumps forever. Repeating that word acts as a permutation modulo the prime at the beginning of the repetition. Eventually a larger prime would be divisible by that earlier prime. Residues modulo 5 extend the argument to the three multipliers in the theorem. [Lean sieve](UnaryJumpSieve.lean) · [Periodic-word proof](PrimeRayPeriod.lean) · [Independent finite check](verify_prime_jump_cycles.py) · [Five cycles and finite length bound](UnaryJumpObstruction.md)

For the fixed-core finiteness step, the finite prime-chain argument makes 128 an ordinary multiplier alongside 2 and 8. The remaining exceptional primes are exactly the ones in bounds 2 and 3. [Fixed-core argument](FixedCore128.lean)

For the limiting prime chains previously obtained with 5 as the sole repeated odd prime, a tail whose jump exponents are 3 modulo 4 must now take jumps of at least 11 infinitely often. On such steps $2048$ divides the successor prime plus one. A separate dyadic estimate shows that the jumps on several rays whose masses give a rational product cannot all have very large gaps at the same times. For two rays the combined ordered jump times obey a Fibonacci upper bound up to an additive constant in the recurrence. The written construction explains how individually large gaps can alternate on integer rays. [Joint-gap proof and limitation](DyadicRayGap.md) · [Checked estimates](DyadicRayGap.lean) · [Two-half setting](../erdos1052-five-classification/SplitBudgetLimits.md)

## Checking the proof

Use Lean 4.33.1, the event's formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Build the two registered reductions `Erdos1052.erdos_1052.R2` and `Erdos1052.erdos_1052.R2.H2.R3` using the event's import names. In this directory compile `UnaryJumpSieve`, `PrimeRayPeriod`, `PrimeRayTransfer`, `PrimeRayTriple`, `FixedCore128`, `PrimeRayCounts` and `FixedCoreEquivalence` in that order. `DyadicRayGap` uses Mathlib directly. The exact original statement and the new top-level theorems passed fresh Lean imports. Their axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. Running `python3 verify_prime_jump_cycles.py` independently reproduces the 39 states and five cycles.
