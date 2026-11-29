# A single endpoint and sharp local moduli

Write \(C(x)=\binom{2x}{x}\), \(D_L(n)=n(n-1)\cdots(n-L+1)\), and \(\kappa_p(x)=v_p(C(x))\). Suppose \(L\ge6\). An ordinary endpoint satisfies \(n\ge L\) and \(D_L(n)\mid C(n)\). Two explicit congruences can turn one such endpoint into a run of \(L\) consecutive integers \(x\mid C(x)\), at precisely the same width.

For each odd prime \(p\le2L-3\), define \(Q_p(L)\) to be the smallest nonnegative power of \(p\) with
\[
                  Q_p(L)+(p-1)/2\ \ge\ L .
\]
Let \(Q(L)\) be their product. The second modulus is
\[
    R(L)=\prod_{\substack{3\le p\le2L-3\\p\ {\rm prime}}}
           p^{\,1+\lfloor\log_p(2L-p)\rfloor}.
\]
Then either \(Q(L)\mid 2n+1\) or \(R(L)\mid n(n+1)\) guarantees \(n-j\mid C(n-j)\) at every \(0\le j<L\). The latter permits a different choice between \(n\) and \(n+1\) for each prime power. [Midpoint theorem](lean/MidpointEndpoint.lean) · [Two-neighbor theorem](lean/SharpEndpoint.lean)

| \(L\) | \(Q(L)\), dividing \(2n+1\) | \(R(L)\), dividing \(n(n+1)\) |
| ---: | ---: | ---: |
| 7 | 3,465 | 363,825 |
| 18 | 347,471,049,150,225 | 1,151,866,527,932,995,875 |
| 19 | 347,471,049,150,225 | 21,885,464,030,726,921,625 |

**The exact original conjecture.** Each one of the two criteria, imposed on one ordinary endpoint for every \(L\ge6\), is equivalent to Erdős #727. A full run at every width implies the factorial-square infinitude theorem by the existing run equivalence. In the reverse direction #727 supplies arbitrarily long intervals of ordinary endpoints at each width. Such intervals hit any chosen residue modulo either modulus. In particular \(Q(L)\) is odd, so \(2n+1\equiv0\bmod Q(L)\) has a solution. Both equivalences and their dependencies on the actual catalogue statement have passed Lean's kernel and its three-axiom audit. The first open ordinary width on this route is 19. [Run equivalence and credits](../README.md) · [Residue supply](lean/ConsecutiveSupply.lean)

## Why the midpoint works

Kummer's criterion counts one carry at level \(p^h\) when \(2(x\bmod p^h)\ge p^h\). Fix \(q=p^e\mid2n+1\). At every level \(h\le e\) the endpoint residue is \((p^h-1)/2\), so it contributes no carry. If \(x=n-j\) is a multiple of \(p\) and \(\kappa_p(x)<\kappa_p(n)\), some level with a carry at \(n\) and none at \(x\) must therefore have \(h>e\). Crossing its half-period gives an integer \(x<y\le n\) with \(p^h\mid2y-1\). Since \(q\mid2n+1\) and \(q\) is odd, \(q\mid n-y+1\), so \(n-y+1\ge q\). Also \(p\mid 2(y-x)-1\), which gives \(y-x\ge(p+1)/2\). Adding the two inequalities yields
\[
                  j\ \ge\ q+(p-1)/2 .
\]
Every \(x\) in the window divides \(D_L(n)\). If \(x\nmid C(x)\), at some prime \(\kappa_p(x)<v_p(x)\le\kappa_p(n)\). The preceding argument handles every odd \(p\le2L-3\) for our modulus. The earlier carry calculation for an ordinary endpoint rules out \(p=2\) at width at least six and forces \(p\le2j-1\) at every remaining failing prime. This proves the assertion. [First possible loss](lean/MidpointEndpoint.lean) · [Binary and odd-prime bounds](../lean/AnchorCrossing.lean)

## Optimality of the local test

Here local sufficiency means that the inequality \(v_p(D_L(n))\le\kappa_p(n)\), together with a permitted residue at \(p\), forces \(v_p(n-j)\le\kappa_p(n-j)\) at every offset. The following examples test precisely this implication. A failure of the all-prime conjecture would require more.

Take any \(q=p^e\) and any residue \(r\bmod q\) with \(q+(p-1)/2<L\). Choose \(0\le a<q\) with \(2r\equiv2a+1\bmod q\), and set
\[
 n=(p^T+2a+1)/2,\qquad j=a+(p+1)/2,\qquad x=n-j=(p^T-p)/2
\]
for large \(T\). This includes \(q=1\). Then \(n\equiv r\bmod q\) and \(j<L\). The base-\(p\) digits of \(x\) are a zero followed by \(T-1\) digits \((p-1)/2\). Thus \(v_p(x)=1\) for \(T\ge2\) and \(\kappa_p(x)=0\). At each level \(k\le T\) with \(p^k>2a+1\), the residue of \(n\) is \((p^k+2a+1)/2\), which gives a carry. Meanwhile \(2(n-i)=p^T+2a+1-2i\) has constant \(p\)-adic valuation for all large \(T\) at every \(0\le i<L\), since each fixed odd difference is nonzero. Hence \(v_p(D_L(n))\) is bounded as \(\kappa_p(n)\) increases. Every residue of every smaller prime-power period can therefore fail.

For the two-neighbor prescription, at \(e\ge1\) with \(p^e+p\le2L\) take \(a=(p^e-3)/2\) in this construction. It gives \(p^e\mid n+1\) and the bad offset \(j=(p^e+p)/2-1<L\). For \(e=0\) and \(p\le2L-3\) use \(a=0\). This proves that the exponent in \(R(L)\) is the least possible for that local prescription. The matched positive direction uses the large prime-power crossing supplied by the ordinary descending test at \(p\). [Sharp positive proof](lean/SharpEndpoint.lean)

The counterexamples persist with *any fixed finite cutoff* at the other primes. For any other fixed prime \(s\), first select a positive representative \(r_s>L\) of its requested residue. Extend the modulus until all valuations \(v_s(r_s-i)\) are fixed. Prescribe enough higher digits \(s-1\) in the endpoint to meet the sum of these demands. Chinese remaindering gives a combined condition modulo some \(V\) coprime to \(p\). To fit it, add high base-\(p\) digits 0 or 1 to the constructed \(n\), at powers above the most significant base-\(p\) digits of both \(n\) and \(x\) and above every frozen valuation depth. Powers with exponents divisible by the order of \(p\bmod V\) are all 1 modulo \(V\). Using a suitable finite number of distinct exponents realizes the chosen residue. The added digits do not create a carry in \(x+x\), which starts with no carries, and retain the low carries in \(n+n\). This proves minimality even for a joint test at any fixed number of primes.

The equivalence between existence of a protected residue at \(p^e\) and the inequality \(p^e+(p-1)/2\ge L\) is kernel-checked. At width 19 an exhaustive classification identifies every protected residue at the least period. The class \(n\equiv6\bmod Q(19)\) is an alternative to the midpoint. Allowing every protected residue at the larger period \(R(19)\) covers approximately 7.95836% of its classes. This proportion is the largest achievable by these prime-local tests using any period at most \(R(19)\). The class counts can be independently replayed using integer arithmetic. [Exact local equivalence](lean/MidpointSharpness.lean) · [Exact valuation in the counterexample](lean/MidpointStability.lean) · [Finite classification and certificates](residues/SingleEndpoint.md)

At width six, \(R(6)=4725\) is also minimal under divisibility for the **actual all-prime implication**. For its three maximal proper divisors the following integers pass \(D_6(n)\mid C(n)\) and the indicated congruence, and fail precisely one self-site prime test by one copy. Every proper divisor divides at least one of these three moduli. The individual factorizations, the positive theorem for 4725, and the full assertion for all its proper divisors have been checked in Lean. [Minimality theorem](lean/MinimalSix.lean) · [Exact integer examples](lean/ActualSix.lean) · [Independent arithmetic replay](residues/certificates.py)

| Modulus dividing \(n(n+1)\) | \(n\) | Unique failing site and prime |
| ---: | ---: | --- |
| \(4725/3\) | 7,939,455,977,474 | \(p=3,\ x=n-5\) |
| \(4725/5\) | 1,235,485,629 | \(p=5,\ x=n-4\) |
| \(4725/7\) | 250,355,979,549 | \(p=7,\ x=n-4\) |

At width 19 we also tested every integer \(19\le n<2^{63}\) in three families: \(Q(19)\mid2n+1\), \(n\equiv6\bmod Q(19)\) and \(R(19)\mid n(n+1)\). Each of the 53,516 distinct endpoints fails within its first five descending factors. The two certificate files can be regenerated from source. An independent verifier uses Legendre's formula and exact Lucas primality certificates. [Enumeration, counts and verification instructions](residue-search/README.md)

Finally \(\log Q(L)=(8/3+o(1))L\) and \(\log R(L)=(3+o(1))L\). Each odd prime up to \(2L-3\) contributes once. An additional copy occurs for \(Q\) at \(p+(p-1)/2<L\) and for \(R\) at \(p\le L\). Third and later copies contribute \(O(\sqrt L\log L)\) in total, since their primes are at most \(\sqrt{2L}\) and each contributes \(O(\log L)\). The prime number theorem gives the two constants. Positive fractions of protected classes have different optimal period growth. [Sharp period theorem](PeriodThreshold.md)
