# Which prime divisors supply the binomial carries?

Write $C(n)=\binom{2n}{n}$. To prove that a product $W$ divides $C(n)$, every prime $p\mid W$ must supply at least $v_p(W)$ carries when $n$ is doubled in base $p$. A carry at level $k$ means $2(n\bmod p^k)\ge p^k$. This package gives unconditional tests at individual prime divisors of cyclotomic values, including composite values. The remaining primes prevent a conclusion for a complete width-19 window or the full statements of Erdős #396 and #727.

## Two Lean results

* **All eight factors at exponent 165.** For each $h\mid165$ let $H=\Phi_{2h}(z)$, $p\mid H$ be prime and $b=H/p$. For $z\ge8$, $A\ge1$, the row-specific bound $8Ac\,b^k\le z^\Delta$ implies $p\mid C(A(z^{165}+1)+j)$ for every integer $|j|\le z$. The constants $k,\Delta,c$ are tabulated. A second theorem counts several carry levels when a power of $p$ divides the row. The explicit factorization $\Phi_{22}(14)=23\cdot11737870057$ proves that its larger prime divides $C(n)$ at all 29 inputs from $14^{165}+1-14$ through $14^{165}+1+14$. [Constants and derivation](Signs.md) · [Prime and prime-power theorems](Actual165.lean) · [Numerical example](Sample165.lean)
* **The top factor at exponent 1155.** Take $z\ge8$ with $z\equiv-1\bmod8$, set $H=\Phi_{2310}(z)$ and $y=(z^{1155}+1)/8$. Every prime $p\mid H$ satisfying $400(H/p)^2\le z$ divides $C(n)$ throughout $y-z\le n\le y+z$. This statement applies whenever such a prime occurs. The Euclidean quotient evaluated at $-1$ is 47. Its residue supplies a $7/8$ starting fraction even though the remainder has positive leading coefficient. [Window theorem](Window1155.lean) · [Euclidean quotient and remainder](TrueQuotient.lean) · [Other rows and exponents](SmallModuli.md)

## What the other constructions cover

| Construction | Result and remaining condition |
|---|---|
| [Exponent families](SignedCores.md) and [propagation](Propagation.md) | Negative polynomial remainders give carries for primes whose complementary factor is sufficiently small. The sign alone leaves larger complementary factors untreated. |
| [Two signed sites](Symmetric.md) | On $z=1+2^G$, $G=165^t$, the factor 2 is fully covered for both width-three tests. At $z^G\pm1$ the near-full-factor threshold is $H^{199/200+\epsilon}$. Middle-site prime factors remain. |
| [Divided pair and undivided triple](HalfPair.md) | For every **fixed** prime bound $B$, infinitely many parameters cover all primes through $B$ at all four targets while making the middle base power-smooth. The finite example checks through 11. For each $p^e\parallel z$, the middle site still requires at least $eG$ carries of $(z/p^e)^G$. |
| [Semiprime parameters](SemiprimePair.md) | For fixed $g=165^t$, $t\ge2$, take $z=1+2pq$ with $p,q$ comparable to $T$. Both parameter primes, all primes through $T^{\eta_g}$ and primes above the stated individual-factor cutoff are covered on the same positive proportion of eligible pairs. Intermediate primes in the remaining factors are open. |
| [A single power divisor](ZeroSite.md) | Many semiprimes $t$ give all the required valuations of $At^D$ at each prescribed bounded shift. Other sites have their own prime divisors. |
| [Frozen polynomial progression](FrozenAnnulus.md) | On a positive lower proportion of parameters, small primes pass and the sizes of the remaining prime powers are bounded. Between the two cutoffs, a carry can still be missing. |

The two Lean results above and the separate degree obstruction have formal statements in this directory. The analytic density arguments and unbounded-family proofs are written mathematics. The scripts verify their indicated finite arithmetic inputs. Schinzel’s Hypothesis H supplies simultaneous prime values in the companion proof. [Companion Schinzel package](../formal/README.md)

## Replay

From this directory, run the six integer programs with Python 3.10 or later and its standard library.

~~~sh
python3 -B replay.py --integers-only
~~~

To run the integer checks and compile the 22 Lean modules, supply an existing compiled formal-conjectures checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, its Lean 4.33.1 binary, and a separate writable build directory.

~~~sh
python3 -B replay.py /path/to/formal-conjectures /path/to/lean /path/to/build
~~~

The replay checks all 30 printed axiom reports against `propext`, `Quot.sound` and `Classical.choice`. It displays Lean's redundant-tactic-sequencing warning and rejects other warnings, including proof placeholders. In the November 29 audit all six integer programs passed. Earlier independent Lean runs checked the two actual-prime results. The earlier combined run stopped at the sequencing warning in HornerDense. The pinned compiled libraries were unavailable for a fresh combined run after that warning was made advisory. [Replay source](replay.py)
