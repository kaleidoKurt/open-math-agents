# Testing both fourth positions on Land's quadratic

For $m\equiv391\pmod{840}$ with $X<m\le2X$, write $a=(m^2-2521)/840$. The first three rows are $a+1,a+2,a+3$ and the two candidate fourth positions are $Q_-=a$, $Q_+=a+4$. All densities below use **all parameters** on this progression as their denominator.

More than **0.9143%** in the lower limit satisfy the full original three-row test and satisfy both new rows at every prime up to $\sqrt X$. For these parameters at least one choice of fourth position has all its remaining missing primes in $(\sqrt X,X^{1.88}]$. The prior one-prime theorem gives an alternative bound on a different set of parameters. Infinitude of complete width-four windows remains open. [One-prime theorem](OnePrimeWidthFour.md) · [Original three-row calculation](ThreeSquares.md)

There is also a limit to determining simultaneous success from the sizes of the two sets. For either new row the upper limiting density of $Q\mid C_Q$, where $C_q=\binom{2q}{q}$, is at most
$$
 \frac{48+\sqrt{442}}{228}=0.30273594\ldots .
$$
The union of the two exact neighbor events therefore has upper density at most $0.60547190$. The certified lower bound for the original triple is $H=0.25503932\ldots$. Even the size of the full union cannot, together with this lower bound alone, force a positive-density intersection. An improvement needs information on how the triple and its neighbors behave on the same inputs, or a sufficiently stronger estimate for the triple.

## The bound at one position

For $0<z\le1$ let $V_z=\sum_{p\le X^z}v_p(Q)\log p/\log X$. Its mean tends to $z$. The quadratic root counts at a good prime are $1+\chi(p)$ for a fixed nonprincipal quadratic character. The first powers give the claimed main term by partial summation. At each good prime power there are at most two roots, so the higher powers contribute $o(1)$ to the normalized mean: the reciprocal prime-power sum weighted by $\log p$ converges, and their interval-end errors after normalization are $O(\pi(X)/X)$. The finite bad primes also contribute $o(1)$ by their fixed root counts at high prime powers. All these masses are bounded by $\log Q/\log X=2+o(1)$, so the higher-power error is negligible for second moments as well.

At $z=1/2$, the variance tends to $1/8$. In the off-diagonal second moment the distinct prime-root counts multiply by the Chinese remainder theorem. The summed endpoint error is $O((\sum_{p\le\sqrt X}\log p)^2/(X\log^2 X))=o(1)$. The diagonal is asymptotic to $(\log X)^{-2}\sum_{p\le\sqrt X}(1+\chi(p))(\log p)^2/p\longrightarrow1/8$.

Form $V$ from $V_{1/2}$ by adding the mass up to $X$ of those primes above $\sqrt X$ for which the valuation test at $Q$ passes. The limiting exponent measure for simple failed primes in this range, before weighting, is $2^{1-\lfloor2/t\rfloor}\,dt/t$, where $t=\log p/\log X$. Repeated hits have negligible weighted mean as above. Thus the mean removed from $V_1$ tends to $(2/3-1/2)/4+(1-2/3)/2=5/24$. In particular $\mathbb E V\to19/24$. This calculation uses the equidistribution at the simple roots of each of the two irreducible quadratic positions. [Prime-root and digit calculation for both neighbors](https://github.com/kaleidoKurt/open-math-agents/blob/8afd5238ff7d3b9b1a58d21453a42326d9e651d8/research/erdos396/window-estimates/extraction/finite/four-sites/FourthSite.md)

When $Q\mid C_Q$, $V=\log Q/\log X$. Indeed $Q<X^2/100$ for large $X$, and any $p>X$ dividing $Q$ has no carry in doubling $Q$ and must fail. Always $V\ge V_{1/2}$. On a subsequence with exact success density tending to $s$, Cauchy–Schwarz on $V_{1/2}$ and the complementary indicator now gives
$$
 2s+\tfrac12(1-s)-\sqrt{s(1-s)/8}\ \le\ 19/24 .
$$
For $s\ge7/36$, squaring yields $19s^2/8-s+49/576\le0$. The bound on $s$ is the larger root. Smaller $s$ already satisfies it.

## Counting two very large prime divisors together

For fixed positive $u,v$ with $u+v<1$, the upper limiting density of the joint event
$$
 P^+(Q_-)>X^{2-u},\qquad P^+(Q_+)>X^{2-v}
$$
is at most $8\log((1-u)(1-v)/(1-u-v))$, where $P^+$ is the largest prime factor. The proof switches the two large primes to their respective cofactors and sieves the remaining two quotients together.

First fix the valuations at the finitely many bad primes on parameter progressions, then divide both polynomials by their fixed parts, as in the single-neighbor cofactor sieve. The upper density of the omitted valuation tails tends to zero. On the remaining progressions the divided polynomials $f,g$ never vanish modulo any of these bad primes, after refining the progressions if necessary. For good primes the roots are simple and disjoint since $Q_+-Q_-=4$. Let $\nu_1,\nu_2$ denote their respective root counts. The cofactors $b,c$ are coprime. Their root classes modulo $bc$ number $\nu_1(b)\nu_2(c)$. Write $s=\log b/\log X$, $t=\log c/\log X$. Each large prime here is unique at its position. [Single-neighbor switching and conditioning](https://github.com/kaleidoKurt/open-math-agents/blob/43deaf56981216667ccce4224d118835006a6831/research/erdos396/window-estimates/quartic/LandSignedSieve.md)

For each such class the two prime quotients have combined exclusion density $g_0(\ell)=(\nu_1(\ell)+\nu_2(\ell))/\ell$ at $\ell\nmid bc$. At $\ell\mid bc$ the excluded fraction is $1/\ell$ by the simple-root lift. Fixed primes can be included in the initial conditioning so that $g_0(\ell)<1$ throughout. Write $A(\ell)=(1-1/\ell)/(1-g_0(\ell))$ on cofactor primes, and extend by products without multiplicities. The reciprocal Selberg denominator is at most $A(bc)/G(R)$, where
$$
 G(R)=\sum_{d\le R}\mu^2(d)\prod_{\ell\mid d}\frac{g_0(\ell)}{1-g_0(\ell)} .
$$
Indeed at a cofactor prime the true local density is lower, and deleting or changing the local factor decreases the full positive denominator by at most the ratio of the two local Euler factors. This follows by splitting its truncated positive sum into multiples and nonmultiples of that prime and bounding the multiples by the local weight times the nonmultiples. On a cofactor box with upper exponents $s_1,t_1$, use $R=X^{(1-s_1-t_1)/2-\eta}$. The minimizing square weights have absolute value at most one. The total residue-count error after expanding their square is $X^{o(1)}R^2$ per cofactor pair, including the classes and the sieve-divisor root counts. Summing over $b,c$ gives $o(X)$.

Let $C$ be the positive coefficient of the double pole in the Dirichlet series of $G$ at zero. Then $G(R)\sim C(\log R)^2/2$. On exponent boxes the cofactor sum with weight
$$
 {\boldsymbol 1}_{(b,c)=1}\frac{\nu_1(b)\nu_2(c)A(bc)}{bc}
$$
divided by $(\log X)^2$ tends to $C\,ds\,dt$ in the sense of measures. Its Euler factor at the origin equals $1+A(\ell)(\nu_1(\ell)+\nu_2(\ell))/(\ell-1)=1/(1-g_0(\ell))$, the factor for the Selberg denominator. More explicitly, the first-order terms of the two-variable series are those of $\zeta(1+z_1)L(1+z_1,\chi_1)\zeta(1+z_2)L(1+z_2,\chi_2)$. The remaining Euler product converges absolutely near the origin. The one-variable series has the same diagonal normalization there, since the ratio of the local values is one at every prime. Fixed bad factors coincide after conditioning. The Laplace transforms of the positive rescaled measures give the displayed box limit, including boxes on an axis.

On letting the box mesh and $\eta$ go to zero the joint density is at most
$$
 8\int_0^u\int_0^v\frac{dt\,ds}{(1-s-t)^2}
      =8\log\frac{(1-u)(1-v)}{1-u-v}.
$$
Taking $u=v=0.15$ and subtracting from $H$ leaves more than $0.1942\%$ with the full triple and a choice of fourth row having all prime factors at most $X^{1.85}$. With $u=v=0.12$ subtract also twice $\sum_{h\ge4}2^{1-h}\log(1+1/h)$ for failures up to $\sqrt X$ in the two neighbors. The lower bound exceeds $0.9143\%$. The central-binomial recurrence transfers either neighbor's individual test to its four-row window at $p>7$, and the finite small primes fail on a set of density zero. The joint sieve above applies only to $u+v<1$. Two missing primes just above $X$ fall outside that range. [Carry transfer at the left and right neighbors](https://github.com/kaleidoKurt/open-math-agents/blob/8afd5238ff7d3b9b1a58d21453a42326d9e651d8/research/erdos396/window-estimates/extraction/finite/four-sites/FourthSite.md)
