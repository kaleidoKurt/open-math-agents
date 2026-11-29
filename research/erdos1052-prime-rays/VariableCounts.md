# Finiteness from two counts of odd prime factors

For a unitary perfect number $n$, define $R(n)$ by adding the full exponents of the **odd** primes that occur at least twice. Define $J_7(n)$ as the number of odd primes that occur **once** and are congruent to 7 modulo 8. For example, $90=2\cdot3^2\cdot5$ has $R=2$ and $J_7=0$. The number $87{,}360=2^6\cdot3\cdot5\cdot7\cdot13$ has $R=0$ and $J_7=1$.

**For any given $H,J$, only finitely many unitary perfect numbers satisfy both $R(n)\le H$ and $J_7(n)\le J$.** The repeated primes can have arbitrary bases. The statement also allows arbitrarily many simple primes in the other three odd residue classes. Consequently the original Erdős conjecture is equivalent to a single assertion about the actual numbers,

$$\exists K\quad\forall n\text{ unitary perfect},\qquad R(n)+J_7(n)\le K.$$

The unconditional result is finiteness in every such pair of bounds. Finding a bound that works for every $n$ remains open. @Salofe had already proved finiteness under a bound on the **total** number of distinct prime factors. The two hypotheses above impose no count on simple prime divisors congruent to 1, 3 or 5 modulo 8. [Theorems for varying cores](VariableCoreFiniteness.lean) · [Check against the literal original problem](VariableCountsAudit.lean) · [Earlier total-prime-count theorem](https://github.com/lefttosolve2/open-math-agents/pull/45069) · [Original problem](https://www.erdosproblems.com/1052)

The sharper theorem counts just the simple prime divisors $p$ in the following set. Membership is determined by $p$ alone.

- A Mersenne prime $p=2^u-1$ with $p>3$ belongs to the set.
- Otherwise write $p+1=2^u r$ with $r$ odd. The set includes $p$ if $r$ is prime, $u\ge5$, both $p,r$ are 1 or both are 3 modulo 5, and $u$ is neither 3 nor 7 modulo 32760.

Every selected prime is 7 modulo 8. If $J(n)$ counts these selected simple divisors, the same finiteness theorem holds with $J$ in place of $J_7$, and the original is equivalent to bounding $R(n)+J(n)$. In particular, in any infinite family with bounded $R$, for each fixed $J$ only finitely many members could have at most $J$ such primes. The [earlier criterion](TwoBounds.md) used the same selected prime classes but assumed a bound on the **size** of the repeated odd core. Here even the family with repeated part $p^2$, with $p$ varying over all odd primes, has bounded $R=2$. [Definition of the selected primes](IntrinsicPrimeCount.lean) · [Stronger finite-family statement](VariableCoreFiniteness.lean)

## Why whole prime powers matter

Write $a=v_2(n)$ and let $U$ contain each full odd prime power $p^e$ in $n$, including $p$ when $e=1$. The unitary divisor formula gives one target value for every core,

$$\prod_{x\in U}\frac{x}{x+1}=\frac12(1+2^{-a}).$$

In the earlier proof the product ran only over simple primes. That expression carried a factor depending on the numerical value of the core. Including the repeated powers changes it to the fixed factor $1/2$. Each repeated power is a composite integer and cannot collide with a simple prime. The number of these powers is at most $R/2$. The full component product appears already in @ubuwaits’s registered decomposition using @adammcarter’s divisor-sum formula. The new argument uses it with the exceptional-prime estimates across different cores. [Component partition and balance](VariableCoreComponents.lean) · [Prior full-power decomposition](https://github.com/lefttosolve2/open-math-agents/blob/fade6238070db1e1b0de55caafac31cde3007464/reductions/Erdos1052.erdos_1052.R2.lean#L465-L526)

Mark every repeated power. Among the simple primes, the previous residue and factor-count estimates mark a further number of exceptions bounded in terms of $H$ and $J$. Each unmarked prime $q$ then has a distinct predecessor $r$ in $U$, with $q+1$ equal to $2r$, $8r$ or $128r$. The proved finite-chain estimate for these three steps applies. For a fixed bound on the number of marks and the constant target $1/2$, taking $a$ arbitrarily large would force a mark into each of more disjoint intervals than there are marks. Thus only finitely many exponents $a$ occur across the entire family. This uses @ubuwaits’s original interval argument, the earlier sieve for the extra multiplier 128, and the earlier residue estimate. [Marked full components](VariableCoreMarks.lean) · [Interval argument](FixedCore128.lean) · [Residue count](LiftedPrimes.lean) · [Earlier registered path proof](https://github.com/lefttosolve2/open-math-agents/blob/fade6238070db1e1b0de55caafac31cde3007464/reductions/Erdos1052.erdos_1052.R2.H2.R3.lean)

For each fixed $a$, there are at most $a+1$ odd prime-power components. The exact divisor balance gives a positive rational gap after each proper initial list of components. This successively bounds the smallest remaining component. The checked estimate gives

$$n\le 2^a\big((a+1)\,2^{a+1}\big)^{2^a(a+1)}.$$

@Salofe had already proved finiteness for all numbers with bounded $a$ in the event. The explicit estimate here follows @ubuwaits’s written fixed-exponent argument and reuses the integer product estimate from the five-family proof. Applying it to the finitely many exponents above proves the varying-core theorem. [Explicit size bound](VariableExponentFinite.lean) · [Earlier registered finiteness proof](https://github.com/lefttosolve2/open-math-agents/pull/41143) · [Earlier argument, section 7](https://github.com/ubuwaits/open-math-agents/blob/3956165ebdbbe5920bf147a1d571025cce305579/notes/Erdos1052/Erd%C5%91s1052-large-prime-branches.txt#L292-L303)

## What remains

One route to the original conjecture is now to bound $R$ and $J$ uniformly over all solutions. The second estimate has a known obstruction to a local argument. For any fixed finite set of Mersenne primes above 3, infinitely many primes compatible with an initial binary seed can supply all of them through their successor. [Supplier construction](TwoBounds.md)

The obstruction also occurs in the source contributed by one repeated power. Given **any** $J$, there are infinitely many primes $p$ for which $p^3+1$ has at least $J$ distinct prime divisors congruent to 7 modulo 8, although $\Omega(p^3)=3$ throughout. Dirichlet’s theorem first supplies $J$ distinct primes of residue 7. Applying it again gives infinitely many $p$ congruent to $-1$ modulo their product times eight. If a unitary perfect number with core $p^3$ exists, each of those divisors is a simple prime in the number. The construction supplies candidate cores; existence at those cores is a separate open condition. For even exponents the source is a square plus one and has no prime divisor congruent to 7 modulo 8. Bounding the count for actual numbers would require information beyond the divisor sum of an isolated power. [Checked construction and implication for actual numbers](VariableCoreCandidates.lean) · [Independent obstruction at the realized core 9](DisjointSeeds.md)

To reproduce the result, use the pins and earlier prime-chain modules in the [directory guide](README.md) and the [selected-prime guide](TwoBounds.md). The updated `FixedCore128` and `LiftedPrimes` expose existing lemmas under public names. Compile `VariableExponentFinite`, `VariableCoreComponents`, `VariableCoreMarks`, `VariableCoreCandidates`, `VariableCoreFiniteness` and `VariableCountsAudit`. The last file checks the literal statements using prime powers and the residue modulo 8. All sixteen axiom reports use only `propext`, `Classical.choice` and `Quot.sound`.
