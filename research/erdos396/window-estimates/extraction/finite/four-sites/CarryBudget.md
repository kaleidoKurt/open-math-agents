# Mean carry bound on the quadratic subsequence

**Theorem.** Fix one of the four classes in [Splitting.md](./Splitting.md). Among $X<T\le2X$ in that class, the lower limiting proportion at which all four sites $n=N+i$ satisfy $v_p(n)\le v_p\binom{2n}{n}$ at every prime $p\le T$ exceeds $0.88264$. Every sufficiently large parameter in that class also passes all $p>(a+13)/2$.

## Polynomials and prime roots

Set $A_0=73T^2-7093$ and $V=(A_0^2-109\cdot180^2)^2$. All four sites have this common numerator up to a constant and a common fixed denominator. Their fourteen irreducible factors over $\mathbb Q$, before rational constant factors, are

- $A_0-180r$ for $r\in\{\pm5,\pm7,\pm11,\pm13\}$,
- $A_0^2-180^2d$ for $d=97,193$,
- the four quadratics $F_1,\ldots,F_4$ from the splitting.

All quadratic discriminants are nonsquares. The even quartics have no even factorization since $d$ is nonsquare. Exchanged quadratic factors would force $7093^2-180^2d$ to be a rational square. Both possibilities fail. The factors are distinct. Exclude temporarily the finitely many primes dividing denominators, leading coefficients, discriminants, resultants and the progression modulus. Each remaining root is a simple root of exactly one site. Mertens' formula with prime-root weight for each irreducible $F$ gives

$$
\sum_{X^u<p\le X^v}\frac{\#\{r\bmod p:F(r)=0\}}{p}
\longrightarrow \log(v/u) \qquad (0<u<v).
$$

Indeed the prime ideal theorem in $\mathbb Q[T]/(F)$ counts prime ideals of norm at most $x$ with asymptotic $\mathrm{Li}(x)$. Except at finitely many primes, degree-one prime ideals correspond to roots modulo $p$ by Dedekind factorization after clearing the leading coefficient. Degree at least two contributes $O_F(\sqrt x)$ prime ideals. Partial summation gives the displayed formula. The same proof with the elementary upper bound $\deg F$ in place of the mean one gives a lower proportion exceeding $0.75$ below.

## Which digits move as $T$ varies?

Parameterize the fixed class by $T=T_0+51840s$. Each site is an integral polynomial $P(s)$ of degree eight. Integrality of its coefficients follows by expanding $a,m,N$ successively, or by refining the class by a fixed denominator and combining the finitely many lifts. Let $x=\log p/\log X$ and $h=\lfloor8/x\rfloor$. Use compact subintervals of $0<x<1$ avoiding $8/j$. On an incident regular root write $s=R+pt$, $0\le R<p$. The $t$ interval has length $H\asymp X/p$. The first base-$p$ digit of $P(s)$ is zero. For higher levels the carry condition is $\{P(s)/p^j\}\ge1/2$.

Retain all levels $9\le j\le h$. Among $2\le j\le8$ also retain $j$ when $V^{(j-1)}\bmod F$ is nonconstant. Translation and nonzero scalar changes of parameter and site preserve this test. The exact polynomial remainders give the following counts. [Integer and rational checker](./verify.py)

| Incident factor | Retained levels up to 8 | Count of factors |
|---|---|---:|
| $A_0-180r$ | $2,4,6,8$ | 8 |
| Each quartic and each $F_i$ | $2,3,4,5,6,7,8$ | 6 |

We verify joint equidistribution of the retained phases in the normalized *root-weighted mean*. For a fixed nonzero integer frequency vector $(k_j)$ expand $\sum k_jP(R+pt)/p^j$. Delete integer-valued higher monomials in the contributions at $j\le8$.

If any active index exceeds eight, take the smallest such index $j$. Modulo integers, the leading coefficient of the degree-eight polynomial is $\gamma\asymp p^{8-j}$ in absolute value, uniformly in $R$. All higher indices have relatively smaller coefficients. Both $1/|\gamma|$ and $H^8|\gamma|$ grow by positive powers on a trimmed exponent interval since $j x<8$. Approximate $|\gamma|$ by $1/q$ with $q$ the nearest integer to its reciprocal. Then $|\,|\gamma|-1/q|\le q^{-2}$ for large $X$. Weyl's inequality gives $o(H)$ uniformly. [Classical Weyl inequality](https://assets.cambridge.org/97805216/05830/excerpt/9780521605830_excerpt.pdf)

Otherwise take the largest active $j$. After removing integers the phase has degree at most $j-1$ and its leading coefficient is $G(R)/p$ modulo one, with $G=k_jP^{(j-1)}/(j-1)!$ integral. Its value at an algebraic root of $F$ is irrational by the remainder test. For each fixed nonzero integer $v$, there exists $D_v\in\mathbb Z[z]$ with no integer roots and $D_v(vG(R))=0\bmod p$ on each regular root (use the irreducible minimal polynomial, clearing fixed denominators). In a dyadic prime band $Y<p\le2Y$ with $Y\gg X^\delta$, a root satisfying $\|vG(R)/p\|<X^{-\eta}$ yields an integer $|w|\le2Y X^{-\eta}$ with $p\mid D_v(w)$. Each $w$ allows only $O_{v,F,\delta}(1)$ primes because $D_v(w)$ is nonzero of polynomial size. Each prime gives at most $\deg F$ roots. Thus the total reciprocal-prime weight of the exceptions is $O(X^{-\eta}+Y^{-1})$ per dyadic band, and $o(1)$ in all. This argument works even when several conjugate roots have the same algebraic derivative value.

Take $j-2$ van der Corput differences with bounded integer shifts. Their resulting linear slope is a nonzero fixed integer multiple of $G(R)/p$ when all shifts are nonzero. Outside the above exceptional roots the geometric sum is $O(X^\eta)=o(H)$ for small enough $\eta$. The diagonal and short-boundary terms vanish by sending $X$ to infinity first and then the fixed shift cutoff to infinity. Repeated Cauchy–Schwarz or the iterated van der Corput inequality gives $o(1)$ in the weighted average of the normalized absolute sums. The Weyl criterion now gives Haar measure of the rectangular no-carry box for the selected digits. This extends the fourth-degree computation in [the preceding root-progression proof](LandQuadraticRange.md).

## Boundary terms and full prime powers

For $P_0<p\le2X$, any repeated factor $p^2\mid N+i$ at a regular prime contributes in total $O(1/P_0)+o(1)$ to the normalized incidence. Hensel gives at most eight roots modulo $p^2$ per site, hence the count is $O(X\sum_{p>P_0}p^{-2}+\pi(2X))$. This covers repeats even for the quartics. Each fixed prime passes with asymptotic probability one. A nonconstant polynomial on $\mathbb Z_p$ has finite zero set, and, off its finitely many critical points, is locally a scaled $p$-adic isometry. Its pushforward is absolutely continuous with respect to Haar measure. Almost every output has finite valuation and infinitely many carries, as follows from the independent base-$p$ digits. Approximate those two conditions by fixed finite-digit events and use uniform distribution of the integer input on residue classes.

For $P_0<p\le X^\delta$ use only the first $k=\lfloor\log_p(cX)\rfloor$ digits, with $c>0$ fixed small relative to the progression modulus. At each simple root Hensel makes the output uniform on all multiples of $p$ modulo $p^k$ over a complete parameter block. Among these the no-carry fraction is at most $((p+1)/(2p))^{k-1}$. One extra block accommodates the incomplete interval. The resulting loss summed over reciprocal-prime exponent bands vanishes as $\delta\downarrow0$. Explicitly, each band $k\le\log(cX)/\log p<k+1$ has bounded harmonic prime mass by the elementary Mertens bound (a bounded error suffices), and $((p+1)/(2p))^{k-1}\le(2/3)^{k-1}$ for odd $p$. Strips at the finitely many internal boundaries on $[\delta,1]$ have total mass tending to zero. For the upper strip $(X^{1-\eta},2X]$ the root-counting error per prime is $O(1/X)$ in addition to $O(1/p)$, giving total loss $O(\eta)+o(1)$. These bounds allow the variable cutoff $p\le T$.

## Numerical lower bound and remaining interval

On $8/(h+1)<x<8/h$, entirely failing the retained digits has probability $2^{8-h}/16$ on each of eight factors and $2^{8-h}/128$ on each of the remaining six. Counting failed primes by their first moment gives the lower bound

$$
1-\left(\frac8{16}+\frac6{128}\right)
\sum_{h=8}^{\infty}2^{8-h}\log(1+1/h)>0.882641 .
$$

The checker uses the upper three-term alternating bound for the logarithm through $h=40$ and the geometric bound $1/(41\cdot2^{32})$ on the rest. With degree bounds in place of the prime ideal theorem the two weights become $16/16$ and $16/128$ respectively, giving a lower bound greater than $0.75$ by the same rational calculation.

For $T<p\ll T^2$, there need not be two input samples on a prime-root progression. This eliminates the averaging interval used in the proof. The example $T=12709$ in [Splitting.md](./Splitting.md) has a certified failure on an old and on a newly split factor in this range. The estimated $0.882641$ therefore measures the two cutoffs in this note. It does not give a lower bound for four complete neighboring self-divisibilities.
