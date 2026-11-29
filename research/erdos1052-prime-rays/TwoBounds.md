# Two bounds equivalent to Erdős 1052

There are finitely many unitary perfect numbers if and only if both bounds below hold. They refer to actual unitary perfect numbers. A unitary divisor is a divisor coprime to its complementary divisor. A number is unitary perfect when its unitary divisors sum to twice the number. [Original problem](https://www.erdosproblems.com/1052) · [The equivalence in Lean](IntrinsicPrimeCount.lean) · [Independent check of the literal statement](IntrinsicAudit.lean)

1. **Bound the repeated odd part.** Among numbers with at least four odd primes of exponent one, bound the product of the full powers of the odd primes whose exponent is at least two.
2. **Bound the count of primes from one explicit set.** There must be an absolute constant bounding how many distinct primes from the set below divide any unitary perfect number.

For an odd prime $p$, write $p+1=2^u r$ with $r$ odd. Include $p$ in the set if either condition holds.

- $r=1$ and $p>3$. These are the Mersenne primes above 3.
- $r$ is prime, $u\ge5$, $p$ and $r$ are both 1 modulo 5 or both 3 modulo 5, and $u$ is neither 3 nor 7 modulo 32760.

The membership test uses only $p$. It does not require factoring the unitary perfect number to decide whether $r$ is present. Every selected prime is 7 modulo 8. Both uniform bounds are open. The theorem with $u\ge5$ uses only the ordinary Lean kernel and the three standard axioms. In a second version $u\ge9$ suffices, using the earlier independently reproduced finite graph calculation in addition to Lean. [Source and scope of the 512 threshold](Progressions.md) · [The two graph checks](PrimeRayOneFive.md)

## Why the two bounds suffice

At fixed repeated odd part $c$, the earlier proof required bounds on Mersenne primes and on long steps $p+1=2^u r$ with $r$ also an ordinary prime factor of the same number. Every counted long step has its top prime in the fixed set above. All the counted Mersenne primes except possibly 3 are also in that set. A bound on the number of selected factors therefore supplies both earlier bounds. Every balanced prime set in that reduction reconstructs an actual unitary perfect number. Conversely, finiteness bounds both quantities by taking maxima over the finitely many numbers. [Earlier three-bound theorem](OriginalFiniteness.lean) · [Reconstruction of the number](FixedCoreEquivalence.lean)

## An exact count on the other side of the divisor equation

Let $w(x)$ count the selected prime factors of $x$ with multiplicity. Write $S$ for the simple odd prime factors, $c$ for the product of the repeated odd powers, and $\sigma^*(c)$ for the sum of the unitary divisors of $c$. Then

$$
\#\{p\in S:p\text{ is selected}\}+w(c)
  =w(\sigma^*(c))+\sum_{q\in S}w(q+1).
$$

A prime congruent to 7 modulo 8 cannot divide $2^a+1$ at any exponent. Quadratic reciprocity makes 2 a square and $-1$ a nonsquare modulo that prime. Applying $w$ to the exact unitary divisor equation proves the identity. It applies to any chosen set of primes congruent to 7 modulo 8. Thus, in the second bound, one may instead bound $\sum_{q\in S} w(q+1)$ separately for each fixed $c$ in the balanced completions of the registered reduction. [Additive identity](MarkedSupply.lean) · [Equivalence with the supplier sum](IntrinsicPrimeCount.lean)

## Why simply counting suppliers leaves a gap

The prime 433 divides $2^{36}+1$, while $433+1=2\cdot7\cdot31$. It can supply both Mersenne primes in the divisor equation. More generally, fix any finite set of Mersenne primes above 3. Infinitely many primes $q\equiv13\pmod{24}$ satisfy $p\mid q+1$ for every chosen $p$ and also $q\mid2^{(q-1)/2}+1$. The proof combines the Chinese remainder theorem, Dirichlet's theorem and Euler's criterion. It makes no assumption about the total number of Mersenne primes. Converting those local divisibilities into a unitary perfect number would require the full global balance. [The 433 example](MersenneSupplyCount.lean) · [Infinitely many local suppliers for each finite set](MersenneSupplierWidth.lean)

The earlier reduction and prime-path estimates credit @ubuwaits, @adammcarter, @DPS0340, @sobrien032 and @mattdorman. The Dirichlet step uses Michael Stoll's proof in Mathlib. [Preceding work and pinned dependencies](Progressions.md)

## Reproduction

Use the published project pins and build order in the [directory guide](README.md) and [preceding proof](Progressions.md). Compile `MersenneSupplyCount` against the same registered R2.H2.R3 module. Compile `MarkedSupply`, then `IntrinsicPrimeCount` against `OriginalFiniteness`. The separate `MersenneSupplierWidth` module imports only Mathlib. Finally compile `IntrinsicAudit`, which spells out the two conditions using the literal registered root type and prints the axioms of all four equivalences.
