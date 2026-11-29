# A part of both binomial windows that divides in full

For every sufficiently large fixed $t$, set $G=165^t$. There are infinitely many odd integers $z=1+2pq$, with $p,q$ prime, for which $X=z^G$ satisfies

$$
 X(z^6-1)\mid {2(X+1)\choose X+1},
 \qquad
 [X(z^6-1)]^2\mid {2(X-2)\choose X-2}.
$$

The construction gives a positive proportion in two prescribed intervals of prime pairs. It covers every prime factor of the middle term, both linear factors $z-1,z+1$, and both quadratic factors $z^2-z+1,z^2+z+1$ together. The proof is unconditional and has been independently reviewed as a conventional mathematical argument. For the three consecutive terms in the full Erdős window the required multiplier is $X(X^2-1)$. The remaining factors include $z^4+z^3+z^2+z+1$ and $z^4-z^3+z^2-z+1$. [Main theorem and proof](QuadraticRows.md)

## Proof dependencies

1. An unbalanced convolution estimate and a sieve for a divisor and its complement give a positive proportion with smooth $z$. Kummer's carry criterion then covers the whole middle term $X$. The smooth proportion has a lower bound independent of $G$, with $x\to\infty$ first. [Middle-site proof](UnbalancedCenter.md) · [Smoothness and carry audit](SmoothBaseAudit.md) · [Fouvry and Radziwiłł](https://arxiv.org/abs/1811.08672)
2. The lower prime range on both outer terms extends to $x^{(G/(G+1))^2}$. Both linear factors are covered in full. [Prime ranges and the linear factors](OuterRange.md)
3. For the two quadratics, large complementary cofactors near the size of $z$ are counted using the norm in the Eisenstein integers. A dimension-two upper sieve bounds the proportion of parameters affected by $O(1/G)$. Smaller cofactors give cancellation in the required carry digits. These estimates cover every prime of the two quadratic factors. [Eisenstein and Kloosterman calculation](BalancedQuadraticErrors.md) · [Complementary-divisor calculation](SwitchedQuadratics.md) · [Independent audit](QuadraticAudit.md) · [Second proof using a lattice in the real special linear group](BalancedQuadraticOrbit.md)
4. For every remaining cyclotomic factor $H$, both tests also hold at its primes $r$ with complementary factor $H(z)/r\le x^{G/(G+1)-1/G}$. Intermediate divisors of the quartic and higher-degree factors remain open. [Complementary factors at every degree](AllCyclotomicCofactors.md)

At the specific exponent $G=27{,}225$, the script checks the entire middle term and both linear factors for $z=6{,}410{,}441{,}343$. The smallest central prime valuations at the two endpoints are $45{,}536$ and $72{,}761$. The respective requirements are $27{,}225$ and $54{,}450$. This finite calculation uses Python integer arithmetic and covers a different prime rectangle. [Reproduce the example](finite_example.py)

Research by @kaleidoKurt with AI assistance. The earlier cyclotomic construction and the fully formal conditional results are available separately. [Previous actual-prime bounds](../actual-prime-bounds/README.md) · [Lean proof that Schinzel's Hypothesis H implies both full Erdős conjectures](../formal/README.md)
