# Quadratic roots modulo prime squares and the third carry

Fix a squarefree integer $d\ne0,1$ and integers $A\ne0,B$. For unramified primes $P<p\le2P$, take both roots $r$ of $r^2\equiv d\pmod{p^2}$ when they exist. In any arc of length $(\log P)^{-2}$ there are $o(P/\log P)$ such pairs with $(A+Bp)r/p^2\bmod1$ in the arc, uniformly in its center. The proof treats real and imaginary quadratic fields. A separate sieve proves absence of limiting point masses by taking the prime limit before shrinking a fixed arc. [Proof for both signs](MixedRootProof.md) · [Independent audit](IndependentAudit.md)

This estimate recovers the third carry coordinate for quadratic factors of two four-site factorial-square families. The bounds below are lower limiting proportions **within each specified parameter progression**. In each row the first bound counts parameters passing the small-prime and linear-factor tests. The second counts a smaller set on which every possible failure lies in the displayed interval.

| Family | All primes through $X$ and all linear factors pass | Remaining interval on a smaller set | Lower proportion of that set |
|---|---:|---|---:|
| Six linear factors, three quadratic branches at issue | $>0.4541831$ | $X<p\le X^{1.507}$ | $>0.0013536$ |
| Four linear factors, four quadratic branches at issue | $>0.5936321$ | $X<p\le X^{1.641}$ | $>0.00066440$ |

Each recovered coordinate saves $\log(5/4)/8+\log(6/5)/16$ in the earlier upper bound for failures. The remaining large primes lie on at most three or four branches, respectively. Full four-site infinitude still requires an estimate for those primes. [Six-linear family](../LandSixLinear.md) · [Four-linear family](../LandQuadraticRange.md) · [Large-prime sieve](../LandSignedSieve.md)

Run `python3 -B check.py` from this directory to replay 10,500 exact reciprocity identities on 1,750 norm representatives, and 1,531 five-difference identities. The seven radicands include three positive and four negative values. The asymptotic counting estimates have written proofs. [Exact verifier](check.py)
