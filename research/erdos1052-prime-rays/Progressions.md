# Which prime factors still need a uniform bound?

Erdős problem 1052 asks whether there are finitely many unitary perfect numbers. A unitary perfect number has unitary divisor sum twice the number. Write $c$ for the product of the full powers of the repeated odd primes in the number. An odd prime factor is *simple* if its exponent is one. The following three bounds together are equivalent to the original conjecture. All three bounds remain open. [Exact original-conjecture theorem](OriginalFiniteness.lean) · [Independent statement check](OriginalFinitenessAudit.lean)

1. Bound $c$ uniformly among unitary perfect numbers having at least four simple odd prime factors.
2. For each fixed $c$, bound the number of simple prime factors $q$ for which $q+1$ is a power of two.
3. For each fixed $c$, bound the number of simple prime factors $q$ satisfying all the conditions below.

For the third bound write $u=v_2(q+1)$ and $r=(q+1)/2^u$. The prime $r$ must also be a simple factor of the number. The two primes must have the same residue modulo five, either 1 or 3. The exponent $u$ must lie outside the classes 3 and 7 modulo 32760. Finally, the relevant size threshold is $u\ge5$ in the theorem checked entirely by the Lean kernel. A second, computer-assisted proof raises it to $u\ge9$. This allows both infinite progressions $32760k+3$ and $32760k+7$ to be omitted at all sizes. [Exact predicates and counting proof](LiftedPrimes.lean)

The second and third bounds concern all balanced completions of a fixed odd powerful $c$ with binary exponent at least five and at least four simple prime factors. A bound may depend on $c$ and must hold across every such completion. Every balanced completion reconstructs an actual unitary perfect number. [Reconstruction](FixedCoreEquivalence.lean)

## Why the progressions can be omitted

If $u$ is in one of the two classes, then $2^u$ agrees with 8 or 128 modulo $336339014011 = 7\cdot11\cdot13\cdot17\cdot19\cdot127\cdot8191$. Among residues coprime to these seven primes there is no directed cycle made of steps $y+1=8x$ or $128x$ modulo this product. The first five primes leave just five possible cycles. On each one, one or three steps give a nonzero translation modulo 127 or 8191. A repeated translation eventually reaches zero. [Kernel proof](UnaryResiduePotential.lean) · [Direct finite check](verify_prime_jump_cycles.py)

This gives a bounded integer height that strictly increases along every such edge. Outside a bounded set of marked vertices, the map sending $q$ to the odd part of $q+1$ is injective. Adding the height increases across these edges cancels the internal terms. This bounds the total number of omitted factors once the remaining exceptional factors and the Mersenne factors are bounded. It also removes transitions between different residues modulo five. A separate path count gives explicit constants, including the endpoints and the exceptional small primes. [Height argument](ShiftPotential.lean) · [Explicit constants](LiftedPhaseThreeCount.md)

## The threshold of nine

Two independent C++ programs showed that the ten primes from 7 through 41 force every surviving sequence of jumps $u\in\{1,5\}$ to become periodic. They used opposite edge directions, different prime orders and different algorithms for strongly connected components. A periodic word cannot continue along increasing primes. Combined with the kernel proof for the pair $\{3,7\}$, this excludes all infinite prime paths using only the multipliers 2, 8, 32 and 128 above five. The resulting proof with $u\ge9$ has one finite computation checked outside Lean. Its remaining implications, including the original-conjecture equivalence, were verified by the kernel. [Two computations and reproduction instructions](PrimeRayOneFive.md) · [Four multipliers](PrimeRayFour.lean) · [512-divisibility proof](PrimeRay512.lean)

A separate kernel certificate verifies restrictions on any hypothetical prime path using only jumps 1 and 5. On every tail starting from index 181, a 5 must occur within 179 jumps, a 1 within 30 jumps and the block 1,1,5,5 must occur somewhere on that tail. This standalone file carries its own copy of the periodic-word proof and can be compiled independently. [Kernel-checked local restrictions](OneFiveCertifiedPatterns.lean)

## Why these residue checks stop here

Take any finite set of odd primes to test and any lower threshold for the jumps. There are increasing odd-integer sequences satisfying the exact recurrence, avoiding every test prime, and staying in either of the two surviving residue classes modulo five. Their jump exponents grow strictly and are always 1 or always 32759 modulo 32760, depending on the choice of sequence. The starting integer is explicitly composite. These sequences show that the recurrence and any fixed finite list of prime-divisibility tests are insufficient to force a uniform bound in these phases. Primality of every vertex and the global unitary-perfect balance are additional arithmetic constraints available for a future proof. [Kernel-checked constructions for every finite sieve](UnaryFiniteSieveBarrier.lean)

## Earlier work

The proof uses @ubuwaits’s fixed-core reduction and @adammcarter’s unitary divisor formula. Earlier registered work by @DPS0340 bounds even high shifts and splits the other shifts using residues modulo three and five. @sobrien032 bounds runs in a different exponent class modulo 31, and @mattdorman separates chain heads from lengths. The two progression classes, the finite prime-chain computations and the bounded-height proof above refine these approaches. [Fixed-core reduction](https://github.com/lefttosolve2/open-math-agents/blob/fade6238070db1e1b0de55caafac31cde3007464/reductions/Erdos1052.erdos_1052.R2.H2.R3.lean) · [Mod-three and mod-five filters](https://github.com/lefttosolve2/open-math-agents/pull/40208) · [Mod-31 run bound](https://github.com/lefttosolve2/open-math-agents/pull/40461) · [Chain decomposition](https://github.com/lefttosolve2/open-math-agents/pull/41978)

## Checking the sources

First compile the previous modules in the order given in [the directory guide](README.md). Use the same pinned Lean, Mathlib and registered reductions. Compile `PrimeRayFour`, `FixedCore512`, `PrimeRay512`, `ShiftPotential` and `LiftedPrimes`. Separately compile `UnaryResiduePotential` after `UnaryJumpSieve`. Finally compile `OriginalFiniteness` and `OriginalFinitenessAudit`. The audit restates the literal prime filter and takes the type of the registered root conjecture. The axioms of both exports are `propext`, `Classical.choice` and `Quot.sound`. The two graph checks for the threshold of nine have exact build commands in [PrimeRayOneFive.md](PrimeRayOneFive.md).
