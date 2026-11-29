# Two infinite families can be omitted from the 512-divisibility count

Write $c$ for an odd powerful core. For a completion in the sense of
$FixedCore512.LongShiftCount$, let $S$ be its simple odd primes and set
$u(q)=v_2(q+1)$ and $d(q)=(q+1)/2^{u(q)}$.
Thus $a\ge5$, $|S|\ge4$, the primes of $S$ do not divide $b=2^a c$,
they lie between $3$ and $\sigma^*(b)$, and
$\sigma^*(b)\prod_{q\in S}(q+1)=2b\prod_{q\in S}q$.

**Theorem.** In the three-bound equivalence for finiteness of the unitary
perfect numbers, the third bound may count only those $q\in S$ such that
$d(q)\in S$, $u(q)\ge9$, and
\[
                 u(q)\bmod 32760\notin\{3,7\}.
\]
The first bound is the uniform bound for the odd powerful core among
unitary perfect numbers with at least four simple odd factors. The second
bounds, for each fixed core, the number of $q\in S$ for which $d(q)=1$.
The large exponents removed by the theorem are $32760k+3$ and $32760k+7$
for $k\ge1$.

## Length of the residue walk

Let $Q=(7,11,13,17,19,127,8191)$. The multiplicative orders of $2$ at
these primes, in this order, are $(3,10,12,8,18,7,13)$. Their least
common multiple with 4 is $L=32760$. Thus a step $y+1=2^u x$ with
$u\bmod L\in\{3,7\}$ acts, modulo every prime in $Q$, exactly like its
representative 3 or 7.

Any finite walk made of these steps, with every vertex coprime to
$\prod Q$, has fewer than 25,000 vertices. Here is the finite input and
its application to both endpoints. Modulo $7\cdot11\cdot13\cdot17\cdot
19=323323$, 116 rounds of deleting vertices without a predecessor or
successor leave 39 vertices on five disjoint cycles. Four cycles use
only 7 and the fifth repeats $3,7,3$. After round $j$ every position at
distance at least $j$ from both ends of the finite walk survives. Hence
discarding at most 116 vertices at each end leaves a segment of one
cycle. A 7-step subtracts one modulo 127. A block $3,7,3$ acts as
$x\mapsto8192x-1033$, a nonzero translation modulo 8191. After at most
two initial positions the blocks align, and within 8191 successive
block-boundary values one must be zero. The resulting upper estimate
$2\cdot116+3\cdot8191+2=24807$ is below 25,000.
[Direct cycle and deletion check](verify_prime_jump_cycles.py)
· [Five-prime proof and cycle table](UnaryJumpObstruction.md)

## Counting the omitted shifts

Fix bounds $A$ for the second class and $B$ for the new third class at
$c$. Let $O$ be the set counted by $B$, $N=\{q\in S:d(q)\notin S\}$,
$Z=\{q\in S:q\le5\text{ or }3\mid d(q)\}$, and mark
\[
 E=N\cup O\cup Z\cup\{q\in S:d(q)\in Z\}.
\]
The registered demand lemmas give $|N|\le2\Omega(c)+2A$,
$|Z|\le v_3(c)+7$, and injectivity of $q\mapsto d(q)$ wherever
$d(q)\in S$. Consequently $|E|\le K$, where
\[
                K=2\Omega(c)+2A+B+2(v_3(c)+7).
\]
Here $\Omega$ counts prime factors with multiplicity.
[Registered demand bounds](https://github.com/lefttosolve2/open-math-agents/blob/fade6238070db1e1b0de55caafac31cde3007464/reductions/Erdos1052.erdos_1052.R2.H2.R3.lean)
· [Mark construction and parity lemma](FixedCore512.lean)

Use every vertex of $S$ and, for each $q\notin E$, draw the edge
$r=d(q)\to q$. Both endpoints exceed five and lie outside $Z$.
They are primes congruent to 1 modulo 3. Therefore $2^{u(q)}r=q+1$
forces $u(q)$ odd. Every edge strictly increases, each unmarked vertex has
one incoming edge, each marked vertex has none, and injectivity gives at
most one outgoing edge. The graph is a disjoint union of exactly $|E|$
paths, counting isolated marked vertices.

The possible residues along a path are as follows. A dash indicates a
zero residue, impossible for these prime endpoints.

| $r\bmod5$ | $q\bmod5$ if $u\equiv1\bmod4$ | $q\bmod5$ if $u\equiv3\bmod4$ |
| ---: | ---: | ---: |
| 1 | 1 | 2 |
| 2 | 3 | — |
| 3 | — | 3 |
| 4 | 2 | 1 |

Residue 4 occurs only at a path's start, and residue 3 is absorbing.
Before a path reaches 3 there are at most two unmarked high edges with
$u\bmod L\in\{3,7\}$, one $4\to1$ and one $1\to2$. Every edge within
the terminal 3 segment acts modulo $Q$ as jump 3 or 7. Indeed, its
exponent is 3 modulo 4. If it is below 9 it equals 3 or 7, and if it is
at least 9 its endpoint lies outside $O$.

Remove the $w=|S\cap Q|\le7$ sieve-prime vertices from these terminal
segments. At most $2w$ edges touch a removed vertex. The remaining
parts comprise at most $|E|+w$ blocks, since a vertex removal increases
the number of nonempty blocks by at most one. Every block consists of
primes coprime to $\prod Q$, including its endpoints. It has at most
24,998 edges by the length bound. This treats all primes at or below
8191, since only the seven members of $Q$ can violate coprimality.

Marked endpoints account for at most $K$ high shifts. Thus the full
512-divisibility count, including the omitted classes, is at most
\[
 K+2K+2w+24998(K+w)
       \le \boxed{25001K+175000}.
\]
This bound is uniform over every completion of $c$. Conversely, a bound
on the full count bounds the displayed subset. Substituting these two
implications in the established fixed-core and root equivalences proves
the theorem. The enlarged alphabet contains arbitrarily large actual
multipliers; the argument bounds how many of its edges need marking
before applying the existing four-multiplier theorem.
[Fixed-core and root equivalences](FixedCore512.lean)
· [Transfer from the 1/5 prime-ray obstruction](PrimeRay512.lean)

**Further restriction.** One may also require $r\equiv q\pmod5$ and their
common residue to be 1 or 3 in the third count. The table shows that each
path has at most three edges changing residue. Thus $3K$ replaces $2K$
in the last estimate, giving $25002K+175000$. The resulting third count
also omits all even $u$, since a same-class pair at 1 or 3 forces an odd
exponent directly modulo 5.
