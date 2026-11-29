# Exact local prime powers for the adjacent endpoint residues

Write \(C(n)=\binom{2n}{n}\), \(\kappa_p(n)=v_p(C(n))\) and \(D_L(n)=\prod_{i=0}^{L-1}(n-i)\). Assume \(n\ge L\ge1\). At a prime \(p\), the premise is \(v_p(D_L(n))\le\kappa_p(n)\) and the conclusion is \(v_p(n-j)\le\kappa_p(n-j)\) at every \(0\le j<L\).

## Exact thresholds

For odd \(p\) and \(e\ge1\), put \(q=p^e\). The premise implies the conclusion for **every** endpoint in the indicated residue precisely at the following widths.

| Residue | Exact range of safe widths |
| --- | --- |
| \(n\equiv0\pmod q\) | \(2L\le q+p\) |
| \(n\equiv-1\pmod q\) | \(2L<q+p\) |
| Either of the two residues | \(2L<q+p\) |
| No residue prescribed | \(p\ge 2L-1\) |

The binary prime needs no residue for \(L\ge6\). Thus the smallest powers for the criterion \(M_L\mid n(n+1)\) at these widths are

\[
 e_p(L)=\min\{e\ge1:p^e+p>2L\}\quad(3\le p\le2L-3),\qquad M_L=\prod_{3\le p\le2L-3}p^{e_p(L)},
\]

with zero exponent at all other primes. The products here and below run only over primes. For \(M_L\mid n\) alone the strict inequality changes to \(p^e+p\ge2L\). The mixed criterion requires a higher power only at primes satisfying \(p^e+p=2L\) for some \(e\ge1\). Their product divides \(\operatorname{rad}(L)\). In particular the extra full factor of \(\lfloor\log_p L\rfloor\) in the elementary sufficient bound can be removed. Squarefree powers fail the local test already for \(p=3\) at every \(L\ge3\) in the mixed criterion.

## Passing in the zero residue

Only \(p\mid j\) needs consideration, and \(j=0\) follows from the premise. For \(j>0\), \(2j\le2L-2<q+p\). Since \(2j\) is a multiple of \(2p\) and \(q\equiv p\pmod{2p}\), it follows that \(2j\le q-p<q\). The recurrence

\[
 \frac{C(n)}{C(n-j)}=2^j\prod_{i=0}^{j-1}\frac{2(n-i)-1}{n-i}
\]

now gives \(\kappa_p(n)-\kappa_p(n-j)=v_p(j)+\kappa_p(j)-v_p(n)\). Indeed the numerator factors have the valuations of \(2i+1\), and the denominator factors after the first have those of \(i\). If \(p^b\Vert j\), doubling \(j\) produces no carries at levels \(1,\ldots,b\) or above \(\lfloor\log_p(2j)\rfloor\). Therefore \(b+\kappa_p(j)\le\lfloor\log_p(2j)\rfloor<e\). The endpoint loses no carries in passing to \(n-j\), which proves the assertion.

## Passing in the negative-one residue

Put \(s=j+1\). Only \(p\mid s\) needs consideration. Since \(2s\le2L<q+p\), we have \(2s\le q-p\) and \(L<q\). Consequently all factors of \(D_L(n)\) have the valuations of \(1,\ldots,L\), and \(v_p(n-j)=v_p(s)=d\). The same recurrence gives

\[
 \kappa_p(n)-\kappa_p(n-j)=v_p((2j+1)C(j))=\kappa_p(j).
\]

Indeed the odd factors now have the valuations of \(2i+3\), with \(2j+1<q\), and \(2j+1=2s-1\) is prime to \(p\). The premise and the \(e\) final digits equal to \(p-1\) give \(\kappa_p(n)\ge\max(v_p(L!),e)\).

Write \(s=pt\). If \(t\ge3\), then \(2j<2pt<p^t\), since \(2t<3^{t-1}\) for \(t\ge3\). Thus \(\kappa_p(j)\le t-1\), and

\[
 d+\kappa_p(j)\le t+v_p(t!)=v_p((pt)!)\le v_p(L!).
\]

For \(t=2,p\ge5\), \(2j=4p-2<p^2\) yields the same bound. If \(t=2,p=3\), then \(j=5,\ \kappa_3(5)=2,\ d=1\), while \(L\ge6\) and \(2L<3^e+3\) force \(e\ge3\). Finally for \(t=1\), \(d=\kappa_p(p-1)=1\), and \(L\ge p\) forces \(e\ge2\). This proves the claim in all cases, including widths unrelated to powers of \(p\).

## Unrestricted primes and the binary case

When \(p\ge2L-1\) is odd and \(p\mid x=n-j\), the lowest digit of \(x+j\) is \(j\) and \(2j<p\). Doubling \(x+j\) therefore has the same carries as doubling \(x\). The local premise suffices.

For \(p=2\), let \(s_2\) be the binary digit sum. Then \(\kappa_2(n)=s_2(n)\) and \(s_2(n)-s_2(n-j)\le s_2(j)\). If \(n-j\) is even, the other terms of \(D_L(n)\) have joint valuation at least \(\lfloor j/2\rfloor+\lfloor(L-1-j)/2\rfloor\), by counting even nonzero displacements. For even \(j\), and for all \(j\ge4\), \(s_2(j)\le\lfloor j/2\rfloor\). To see the latter inequality for odd \(j=2k+1\ge5\), use \(s_2(k)\le k-1\) for \(k\ge2\). For \(j=1,3\) the second flank supplies the extra factor of two when \(L\ge6\). Hence the local binary premise suffices. At \(L=1\) it also suffices. For \(L=2,3\) the least positive binary exponents on the zero and negative-one residues are respectively \(1,2\). For \(L=4,5\) they are \(1,4\). Indeed an even endpoint has only even relevant offsets. For an odd endpoint \(n\equiv-1\pmod4\), the site \(n-1\) has valuation one. If \(n\equiv-1\pmod{16}\) the site \(n-3\equiv12\pmod{16}\) has valuation two and at least two binary ones. For necessity, \(n=5,j=1\) at widths 2 and 3 and \(n=7,j=3\) at widths 4 and 5 pass their binary premise and fail at \(n-j=4\).

## Sharpness with every prescribed finite prime test

When a displayed threshold is exceeded choose the following anchor \(r\) and failing offset \(j\).

| Case | \(r\) | \(j\) |
| --- | --- | --- |
| Zero residue | \((q-1)/2\) | \((q+p)/2\) |
| Negative-one residue | \((q-3)/2\) | \((q+p-2)/2\) |
| Unrestricted | \(0\) | \((p+1)/2\) |

In all three cases \(0\le j<L\) and \(j=r+(p+1)/2\). For large fixed \(K>e\) let

\[
 n=(p^K+2r+1)/2+p^K u,\qquad n-j=(p^K-p)/2+p^K u.
\]

In the unrestricted case omit the condition \(K>e\). Take \(K\ge2\) and all base-\(p\) digits of \(u\) at most \((p-1)/2\). The latter expression has units digit zero, valuation one and zero carries. In the two prescribed residues the congruence exponent is exactly \(e\). Every \(2r+1-2i\) for \(0\le i<L\) is nonzero. Once \(K\) exceeds their valuations the parent demand is the fixed integer \(\sum_{i<L}v_p(2r+1-2i)\). For every level \(h\le K\) with \(p^h>2r+1\) the residue of \(n\bmod p^h\) is \((p^h+2r+1)/2\), so it gives a carry. Taking \(K\) sufficiently large forces the local descending test independently of \(u\).

Fix any finite set of other primes and any one prescribed residue for each modulo a fixed prime power. At each such prime \(\ell\) choose a negative representative \(b\) in the prescribed class. Take \(h\) large enough for the prescribed modulus to divide \(\ell^h\) and for \(\ell^h>L+|b|\). Put \(a=\sum_{i<L}v_\ell(b-i)\). The congruence \(n\equiv b\pmod{\ell^{h+a}}\) fixes the descending demand at \(a\) and supplies at least that many carries from digits equal to \(\ell-1\) in positions \(h,\ldots,h+a-1\). CRT combines the resulting constraints into \(u\equiv R\pmod U\) with \((U,p)=1\).

Every such class has a representative with digits in \(\{0,1\}\): if \(U>1\), a sum of \(c\) powers of \(p\) at distinct positions divisible by \(\operatorname{ord}_U(p)\) represents \(c\) for each \(0\le c<U\). Choose one suffix length \(b_0\) large enough for all representatives. Append to every admissible high prefix \(v\) a suffix representing \(R-p^{b_0}v\pmod U\). This gives distinct admissible integers \(u\). Consequently the number of resulting simultaneous finite-test counterexamples below \(X\) is

\[
 \gg_{p,L,e,U} X^{\log_p((p+1)/2)}.
\]

At the **first** unsafe width for either prescribed sign and \(e\ge2\), this exponent is exact even if the auxiliary tests are removed. All earlier offsets pass by the immediately preceding width. The remaining offset \(j=L-1\) has \(v_p(n-j)=1\), since its residue modulo \(p^e\) is \((p^e-p)/2\). Its failure is therefore equivalent to having zero carries, which allows only \((p+1)/2\) choices at each base-\(p\) digit. This proves the matching upper bound.

## Genuine counterexamples at width six

**Theorem.** Among divisors of \(4725=27\cdot25\cdot7\), the only \(d\) for which every genuine width-six descending endpoint satisfying \(d\mid n(n+1)\) has all six self-dividing sites is \(d=4725\).

The local theorem proves sufficiency. For each prime \(p\mid4725\) the following endpoint meets the full divisibility \(D_6(n)\mid C(n)\) and the residue condition \(4725/p\mid n(n+1)\). Its only self-test failure is at the displayed pair \((p,j)\); in each case the valuation misses by exactly one. The final columns give valuations at \(p\). Every proper divisor of \(4725\) divides at least one of these three reduced moduli.

| \(n\) | \(n\bmod(27,25,7)\) | \(p\) | \(j\) | \(D_6(n),C(n)\) | \(n-j,C(n-j)\) |
| ---: | --- | ---: | ---: | ---: | ---: |
| 7,939,455,977,474 | (17,24,0) | 3 | 5 | 2,7 | 1,0 |
| 1,235,485,629 | (0,4,0) | 5 | 4 | 4,4 | 4,3 |
| 250,355,979,549 | (0,24,4) | 7 | 4 | 5,5 | 5,4 |

For example, the six terms in the middle row have factorizations

\[
\begin{array}{ll}
3^5\cdot7\cdot89\cdot8161,&2^2\cdot13\cdot67\cdot131\cdot2707,\\
83\cdot317\cdot46957,&2\cdot3\cdot71\cdot281\cdot10321,\\
5^4\cdot11^2\cdot17\cdot31^2,&2^3\cdot151\cdot491\cdot2083.
\end{array}
\]

For the 3-example the search used the zero-carry family \(n=17+27u\) with ternary digits of \(u\) in \(\{0,1\}\). For the 5- and 7-examples it used \(x=p^{\kappa_p(t)+1}t,\ p\nmid t,\ n=x+4\), forcing a one-carry deficit at \(x\). When \(p^{v_p(x)}>8\), the parent still passes at both primes, as \(\kappa_p(4)=1\) and \(v_p(4!)=0\). The verifier uses independent trial division on every term, sums the resulting prime exponents and applies Legendre's factorial formula at every required prime. It also checks every other site and that the three reduced moduli do divide \(n(n+1)\). The smaller squarefree-aligned example \(n=138064100\) has \(v_3(n-5)=5>\kappa_3(n-5)=4\), with \(D_6(n)\mid C(n)\) and \(25\mid n,\ 7\mid n+1\). [Verification with all factor rows and valuations](./certificates.py)

## Implication for the original problems

Any genuine \(D_L(n)\mid C(n)\) with \(M_L\mid n(n+1)\) supplies \(L\) consecutive self-dividing sites. Requiring one such endpoint at cofinally many widths is equivalent to #727, using the established equivalence between arbitrarily long runs of self-dividing sites and #727. In the converse direction #727 supplies arbitrarily long intervals of genuine descending endpoints at each fixed width, so one can choose an endpoint divisible by \(M_L\). [Earlier progression theorem and exact formal source](../../README.md)

For scale, \(\log M_L=\vartheta(2L-3)+\vartheta(L)+O(\sqrt L)\sim3L\), by the prime number theorem and Chebyshev's bound. The first exponent at every odd prime contributes \(\vartheta(2L-3)-\log2\), and the second contributes \(\vartheta(L)-\log2\). All remaining exponents contribute at most \(\sum_{j\ge2}\vartheta((2L)^{1/j})=O(\sqrt L)\), with the sum stopping at \(j\le\log_2(2L)\). Bare #396 gives no prescribed residue for its single endpoint. The sharpness construction controls an arbitrary **fixed finite** set of primes. An unrestricted all-prime descending assertion for its infinite family requires further input.
