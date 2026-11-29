# Prime chains with jumps 1 and 5

**Result.** There is no infinite chain of primes greater than 2 satisfying
$p_{i+1}+1 = 2^{u_i}p_i$ with every $u_i$ either 1 or 5.
No congruence assumption on the initial prime is required. Consequently,
a prime ray whose exponents are eventually 1 modulo 4 has infinitely many
jumps of at least 9.

## Finite computation

The modulus is the product of 7, 11, 13, 17, 19, 23, 29, 31, 37 and 41,
or 10,141,675,450,907. There are 5,518,098,432,000 units modulo this
number. Once a unit has a unit predecessor under $2^u x-1$, it also
avoids $-1$ modulo every listed prime. The number of residues satisfying
both local conditions is 2,833,081,626,375.

Begin with one vertex and two loops labelled 1 and 5. Add one prime
$q$ at a time. Above a vertex $v$, keep a separate state for each
permitted residue modulo $q$. For an edge labelled by a word $w$,
apply the affine maps for *every letter* of $w$. An intermediate zero
invalidates the entire edge. The new destination records both the old
destination and the final residue modulo $q$.

A path in a finite directed graph eventually stays in one strongly
connected component. Delete edges between different components. A
component with one internal outgoing edge at each vertex has a periodic
sequence of original letters, since each edge retains a fixed finite
word. In every other recurrent component, keep only vertices with two
internal outgoing edges. From each remaining vertex, follow each choice,
then each uniquely determined edge until another remaining vertex is
reached. Such a vertex must be reached, since a closed deterministic
cycle would otherwise prevent a return to the original branch. Concatenate
all the traversed labels in order. An aperiodic trajectory still has an
infinite representation in the resulting graph. Discarded deterministic
components cannot introduce aperiodicity on a later lift, since a lift
preserves the original word.

| Prime added | Recurrent vertices with two internal outgoing choices |
| ---: | ---: |
| 7 | 3 |
| 11 | 23 |
| 13 | 157 |
| 17 | 1,202 |
| 19 | 10,890 |
| 23 | 101,619 |
| 29 | 906,063 |
| 31 | 3,841,780 |
| 37 | 5,148,166 |
| 41 | **0** |

The final forward lift examines 200,778,474 compressed states. Removing
vertices with no incoming or outgoing edge in the current graph leaves
14,274 before the final component calculation. The zero in the table
counts recurrent vertices with two choices. Deterministic periodic
orbits can survive.

## Passage to primes

The prime chain is strictly increasing, so its tail avoids every prime
dividing the modulus. The preceding computation makes its jump word
eventually periodic. Fix the first prime $P$ of a repeating tail.
Composition of one full period has the form $x\mapsto 2^Kx-C$,
a permutation modulo $P$. Its orbit starting at zero returns to zero
after a positive number of periods. This makes $P$ divide a later,
strictly larger prime, a contradiction. The team's Lean theorem
`PrimeRayPeriod.no_eventually_periodic` proves this last step.
The related exclusion for jumps 1 and 3 is due to
[@ubuwaits](https://github.com/lefttosolve2/open-math-agents/blob/f3f6208998d799a0e6b41fcb4a525b2332013af1/reductions/Erdos1052.erdos_1052.R2.H2.R3.lean).

## Reproduction

Both C++17 programs use only the standard library. No generated graphs
are needed as inputs. The compact forward checker uses Tarjan's
algorithm. The independent checker follows the inverse affine maps,
allows all nonzero residues at each lift, changes the prime order, and
computes components with Kosaraju's two-pass algorithm. A component of a
finite graph is a directed cycle if and only if its reversal is a directed
cycle. Both checkers verify the component order on every retained graph
before discarding cross-component edges.

```sh
clang++ -O3 -std=c++17 ray_peeled.cpp -o ray_peeled
./ray_peeled 0 220000000 7 11 13 17 19 23 29 31 37 41
clang++ -O3 -std=c++17 RayOneFiveVerify.cpp -o RayOneFiveVerify
./RayOneFiveVerify
```

The forward run completed in 52.18 seconds with peak resident memory
4,700,061,696 bytes. The inverse-map run completed in 59.40 seconds
with peak resident memory 5,708,791,808 bytes. Its final lift inspected
205,926,640 compressed candidates, retained 6,827 after its independent
degree trim, and found zero recurrent forks.

| File | SHA-256 |
| --- | --- |
| `ray_peeled.cpp` | `bdbdc04eab73382934f29c9dd9f63d31fbbaaf0916a7a767056ad9108bb91d41` |
| `RayOneFiveVerify.cpp` | `f43588a07fd1552d0af14e4ae9bdb1db9e9fbcf71b82c1653a96237c37927de4` |

These checks cover the finite arithmetic and graph reduction. The
ordinary Lean kernel has checked the implication from an eventually
periodic jump word to the contradiction for primes. A Lean replay of
the ten-prime calculation is a separate verification step.
