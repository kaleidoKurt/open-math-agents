# A cubic family with more than 70% width-three factorial squares

For $m=83+120t$ put $n=(m^3-49m)/120-2$. As $X\to\infty$, more than $70.0366\%$ in the lower limit of the parameters with $X<m\le2X$ satisfy
$$((n+3)!)^2\mid(2n)!.$$
This also holds on every fixed subprogression. It gives infinitely many width-three witnesses on a cubic sequence. Land proved infinitude for width three on a quadratic sequence. The exact registered large-prime proof uses that quadratic. The result here gives a different polynomial and identifies a single irreducible cubic whose simultaneous control would extend it to width four. [Land’s partial proof](https://github.com/beetree/math_erdos_727/blob/2c0f2bbbbba46f82011a232233bd0c852c197439/erdos_727_partial_proof.tex) · [Registered large-prime Lean proof](https://github.com/kaleidoKurt/open-math-agents/blob/da2f1e9a32e095423acd3f88047c60806cb1f1aa/proofs/Erdos727.erdos_727.R1.H3.lean)

## The nine linear factors

The three rows have numerators $m^3-49m-120$, $m^3-49m$ and $m^3-49m+120$. Their respective roots are $(-5,-3,8)$, $(-7,0,7)$ and $(-8,3,5)$. In the following, $q=n+i$ is the row for the root $c$, $1\le i\le3$, and $C(j)=\binom{2j}{j}$. Away from the fixed primes dividing 120 or a difference of roots, any prime hitting a row divides just one root factor $m-c$. The mean number of $p>P$ hitting such a factor twice is $O(1/P)+o(1)$ by counting the progression modulo $p^2$ up to $p=O(\sqrt X)$. Every fixed prime has failure density zero. Indeed, the valuations of the three rows are bounded in probability, and the map $m\mapsto n$ is locally a bijection between scaled $p$-adic balls away from its finitely many critical points. Almost every image point supplies arbitrarily many carries in its prefixes. Periodicity transfers each fixed prefix to the progression average.

For $p>6$ dividing $q$ the central-binomial recurrence gives $v_pC(n)=v_p(q)+v_pC(q)$. At a simple hit the squared window fails if and only if doubling $q$ has no carry. Write $m=c+p k$. The exact expansion is
$$120q=(3c^2-49)pk+3c(pk)^2+(pk)^3.$$
For a fixed unit residue $s$ of $p$ modulo 120, $k\equiv (83-c)s^{-1}\pmod{120}$. Sample size in each prime-root progression is $\asymp X/p$ on compact exponent bands below $p=X$. [Lean polynomial identity](CubicShapeObstruction.lean)

## Which digits can fail

Write $\alpha=\log_Xp$, $j=\lfloor3/\alpha\rfloor$, working first on compact subintervals away from transition points. Levels $2,\ldots,j$ can carry. The test at level $l$ is whether the fractional part of $q/p^l$ is at least $1/2$. For $\alpha>1/2$, the fractional part at level two approaches
$$k^2(83+2c)/120\pmod1$$
with correction $(3c^2-49)k/(120p)$, whose sign is fixed. For $c\ne0$ and $\alpha>2/3$, level three approaches $k^3/120\pmod1$ with correction of sign $c$, since $3ck^2/(120p)$ dominates the remaining term. For $c=0$ the correction is $-49k/(120p^2)$. Level three therefore freezes already at $\alpha>1/3$. At a limiting fractional part of zero a positive correction fails. At one half a negative correction fails.

The other active levels are jointly uniform modulo one on the root progression. To see this, put $k=k_0+Lv$, where $L$ includes 120 and any fixed parameter modulus. The sample length is $H\asymp X/p$. In a fixed nonzero integer Fourier mode involving any level $l\ge4$, choose the smallest such $l$. The cubic leading coefficient, after discarding constant phases at lower levels, has size comparable to $p^{3-l}$. It tends to zero and its product with $H^3$ grows as a positive power of $X$, since $l\alpha<3$. The cubic Weyl estimate gives $o(H)$ uniformly in the lower coefficients. Explicitly, for leading coefficient of magnitude $\lambda\to0$ and $H^3\lambda$ growing by a power, apply Dirichlet approximation with denominator bound $Q=\lfloor\sqrt{H^3/\lambda}\rfloor$. Its reduced numerator cannot vanish since $Q\lambda\to\infty$, so the denominator is $\gg1/\lambda$ and $\le Q=o(H^3)$, with power margins. The ordinary Weyl inequality now gives the assertion. For $c\ne0$ when level three is active and higher frequencies vanish, the leading coefficient is quadratic of order $1/p$, with $H^2/p\to\infty$. Level two alone has a nonzero linear coefficient of order $1/p$, with $H/p\to\infty$. For $c=0$ the two lower phases have linear coefficients of orders $1/p$ and $1/p^2$. The leading active term dominates, and $H/p^2\to\infty$ whenever level three is unfrozen. The geometric sum then gives cancellation. Weyl’s criterion gives uniform measure for every remaining digit box.

Summing the rounding errors for counting one root modulo each prime costs $O(\pi(O(X))/X)=o(1)$. The finitely many compact-band strips omitted at the ends have harmonic mass tending to zero with their widths. For the tail $p<X^\varepsilon$, outside finitely many primes the root is simple. In a complete block modulo $p^h$ beginning with $p\mid q$, Hensel lifting makes the next $h-1$ digits uniform. At most $((p+1)/(2p))^{h-1}$ avoid a carry. Take $p^h$ at most the fixed-progression sample length and use complete blocks plus at most one more block. Each resulting range $Y^{1/(h+1)}<p\le Y^{1/h}$ has bounded prime harmonic mass uniformly, by partial summation and the elementary prime-count upper bound; here $Y$ is a fixed multiple of $X$. The geometric tail tends to zero as $\varepsilon\downarrow0$. The prime number theorem in the fixed reduced classes modulo 120 now evaluates the sums over every retained band. This is the cubic version of Land’s prime-root count. [Quadratic first-moment argument](ThreeSquares.md)

## The mean and its consequence

For a nonzero root define $f_1$ and $f_{23}$ as the fractions of unit classes in which the second digit fails and both frozen digits fail, respectively. Its mean number of failing primes is $I_0+f_1 I_1+f_{23}I_2$, where
$$
 I_0=\sum_{j\ge6}2^{1-j}\log(1+1/j),\quad
 I_1=\tfrac18\log(6/5)+\tfrac14\log(10/9),\quad I_2=\tfrac12\log2 .
$$
Indeed the ranges with zero, one and two frozen digits are cut at $1/2$ and $2/3$. In a band with $a$ frozen digits, conditioned on all of them failing the remaining failure fraction is $2^{1+a-j}$. In order of roots $-8,-7,-5,-3,0,3,5,7,8$, the numbers of failing second-digit classes among 32 units are $(16,0,0,0,0,0,16,0,0)$. The numbers failing both digits are $(8,0,0,0,0,0,8,0,0)$. At root zero exactly 16 classes fail the frozen third digit. In the extra range $1/3<\alpha<1/2$ its early freezing removes one random digit while its class fraction contributes $1/2$, giving the same integrated weight as an unfrozen digit. Above $1/2$ the second digit always passes there. Thus the total limiting mean is
$$9 I_0+I_1+I_2/2=0.2996330848\ldots<0.299634.$$
Each unsuccessful parameter has at least one failing prime. The complement therefore has lower limiting proportion above $0.700366$. The verifier checks all 288 root-and-unit combinations and bounds the logarithms and infinite tail by rational arithmetic. [Exact residue and inequality verifier](cubic_density.py)

The same computation applies to any hypothetical cubic splitting four consecutive levels. All twelve roots are simple and nonzero by the geometric obstructions. Normalize to $X^3-AX$ with integral roots and positive level difference $D$, and choose a class $m\equiv b\pmod D$ for which the rows are integral. Replace 120, 83 and 49 above by $D,b,A$ respectively. Write $W_1$ and $W_{23}$ for the summed fractions of failed second digits and of both failed frozen digits over all twelve roots. The limiting mean of failing primes is then exactly
$$12I_0+W_1 I_1+W_{23}I_2.$$
A value below one would prove width-four infinitude outright. [Geometric obstructions and 177 exclusions](CubicShapes.md)

## The fourth row on the explicit cubic

Here $q=n+4=(m^3-49m+240)/120$. The numerator is irreducible over the rationals. Its only real root lies strictly between $-9$ and $-8$ (its discriminant is negative), and it is monic integral. A lower dyadic limiting proportion above $0.299634$ of parameters satisfying $q\mid C(q)$ would suffice for infinitely many width-four windows. For each $p>8$ dividing this fourth row the same recurrence contributes one copy of its valuation, and $q\mid C(q)$ contributes the second. The finitely many smaller primes satisfy the full four-row demand outside a density-zero set. It would also suffice to control the fourth row on a positive proportion of the parameters that already pass the triple.

| Parameter range | Width three passes | Fourth row passes alone | Complete width four passes |
|---|---:|---:|---:|
| $0\le t<8192$ | 5,543 | 717 | 488 |
| $8192\le t<16384$ | 5,730 | 781 | 533 |

These are exact finite counts. They give 1,021 genuine width-four examples and leave infinitude open. In this sample the fourth row passed alone about 9.1% of the time, so the sufficient 29.9634% marginal bound is a poor empirical fit. A proof based on the simultaneous behavior of the fourth row and the nine linear factors would require less. Two implementations checked the sample, one using Kummer carries on the complete factorizations and one using Legendre valuations with the nine split factors. Primality testing is deterministic in the range by the twelve-base result of Sorenson and Webster. [Standalone replay](cubic_sample.py) · [Primality bound](https://arxiv.org/abs/1509.00864)
