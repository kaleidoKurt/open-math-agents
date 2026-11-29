# Large prime factors in the two quadratic rows on the unbalanced semiprime sequence

Use the rectangle of `UnbalancedCenter.md`: $G=165^t$, $\theta=1/(G+1)$, $u=1-\theta$, $p\in x^\theta I$, $q\in x^uJ$ prime, $z=1+2pq\asymp x$, $X=z^G$. Let $S$ count its pairs. Fix $0<\epsilon<1/24$. In the limiting statements $G$ is fixed first and $x\to\infty$. Write $H=z^2+s z+1$, $s=\pm1$. These are the order-three and order-six rows, respectively. The sign convention here is $s=+1$ for order three.

**Proposition.** For any fixed $\eta\in(0,1/10)$ and all sufficiently large $G$, the upper limiting relative loss from failures of the full two endpoint tests at primes of either quadratic row in
$$
                  x^{1+\theta+\eta}\le r\le x^{5/3+\epsilon}
$$
is $O(\eta^{-2}\exp(-cG))$, with absolute constants. In particular one can take $\eta=1/G$. Together with the negative-remainder bound of `OuterRange.md` this applies to *all* quadratic-row primes $r\ge x^{1+\theta+1/G}$. The known lower test ends at $x^b$, $b=(G/(G+1))^2$. This proposition itself leaves the interval between the two cutoffs untreated. The conclusions concern the semiprime rectangle before further conditioning. Because the smooth-middle subfamily has positive lower relative density bounded uniformly below in $G$, an $o_{G\to\infty}(1)$ loss may be subtracted from that proportion.

**The switch.** Write $m=H(z)/r$. Throughout the range,
$$
 x^{1/3-\epsilon+o(1)}\le m\le x^{u-\eta+o(1)},\qquad \gcd(m,2p)=1.
$$
The last assertion holds for the rectangle at large $x$ since $H$ is odd and $z=1\bmod p$, $H(1)\in\{1,3\}$. For fixed $p,m$ there are at most $\nu(m)$ classes $q_0\bmod m$ such that $H(1+2pq_0)=0\bmod m$, where $\nu(m)$ counts its ordinary quadratic roots. On each of them write $q=q_0+m v$. The full interval has length $U=|J|x^u/m\gg_G x^{\eta/2}$. We count on the full interval for every such $m$, dropping the additional condition on $r$. This only enlarges the upper bound. The tested primes exceed $z$ by a power of $x$, so $r^2>H(z)$. Outside $2G$ the prime is simple in its signed site and distinct from the middle and the other signed site. A single level $k\ge2$ with $\{X/r^k\}\in(.51,.99)$ supplies a higher carry at both $X+1$ and $X-2$; the earlier endpoint also has a first-level carry from its residue $-1$ or $-3$.

**Reciprocal tails.** For $12\le k\le G/2$, divide $z^G/H(z)^k=Q_k(z)+E_k(z)$ into its integer polynomial part and its proper rational fraction. There are integers $c_k\ne0$ and $\Delta_k\in\{1,2\}$ such that
$$
 E_k(z)= c_k z^{-\Delta_k}+O_G(z^{-\Delta_k-1}).
$$
The expansion can be differentiated any fixed number of times termwise at positive large $z$, with the corresponding differentiated errors. Indeed the series $(1+s y+y^2)^{-k}=\sum_{j\ge0}e_j y^j$ obeys
$$
 (j+1)e_{j+1}=-s(j+k)e_j-(j+2k-1)e_{j-1},\qquad e_0=1,\ e_{-1}=0.
$$
It cannot have two consecutive zero terms. Multiplication by $z^{G-2k}$ and substitution $y=1/z$ prove the claim including the uniform derivative expansion at each fixed $G$.

Use the levels $k=12,20,28,\ldots\le G/2$. The phase at each level equals $m^kE_k(z)$ modulo one. For a fixed nonzero Fourier vector let $k_*$ be its last active index. In the entire switched range, $m\ge x^{1/4+\delta_0}$ for some absolute $\delta_0>0$ at large $x$. The ratio of the scale of the largest term to that of any earlier term is $\gg m^8/x$, so the last term dominates even after any fixed number of differentiations. On any sieve progression $v=v_0+d w$ with $d\le R^2$, $R=x^{\eta/10}$, put $N=U/d\gg_G x^{\eta/2}$ (using the exact stronger lower bound $U\gg_G x^\eta$). For each fixed derivative order $j\ge1$, the absolute $j$th derivative of the full Fourier phase in $w$ is bounded above and below by fixed positive multiples of $Y N^{-j}$, where
$$
                 Y=m^{k_*}x^{-\Delta_{k_*}}.
$$
This uses $z\asymp x$ and $2pmd\asymp_G x/N$, with fixed rectangle width. The termwise leading derivative of $z^{-\Delta}$ never vanishes. Uniformly, $Y\ge x^{c_0}$ for an absolute $c_0>0$, and $Y\ll_G x^{G/2}$. Choose fixed $j\ge2$ larger than $2(G+4)/\eta$ so $Y/N^j\le x^{-c_0'}$. The classical van der Corput $j$th derivative estimate for an interval of length $N$ with $\lambda\le|f^{(j)}|\le C\lambda$ gives a normalized power saving as soon as $N$, $N^j\lambda$ and $1/\lambda$ all grow by powers of $x$. For example one may use the higher derivative bound $\ll_{j,C,\delta} N^\delta(\lambda^{1/(j(j-1))}+N^{-1/(j(j-1))}+(N^j\lambda)^{-2/(j^2(j-1))})$, with arbitrarily small fixed $\delta>0$. This gives $O_G(Nx^{-c_{G,\eta}})$ for every nonconstant Fourier sum. All constants may also depend on the finite Fourier polynomial chosen for this $G$. The saving can be arbitrarily small in terms of $G$ without altering the sieve level below.

**Simultaneously upper-sieving the two primes.** The variables subject to primality are the integer polynomials $q_0+m v$ and $H(1+2p(q_0+mv))/m$. For every $\ell\nmid6pm$ their product has $g(\ell)=2+\chi_{-3}(\ell)$ forbidden classes modulo $\ell$: the linear factor has one and the quadratic has $1+\chi_{-3}(\ell)$, disjoint since $H(1)=1$ or 3. Drop the sieve primes dividing $6pm$. Use Selberg weights supported on squarefree divisors $d\le R$, with $\lambda_1=1$ and $|\lambda_d|\le1$. Every desired prime pair has weight 1. The main quadratic form is bounded by
$$
 \frac{C}{(\log R)^2}\prod_{\ell\mid mp}(1+C/\ell).
$$
For a direct uniform bound, its Selberg denominator is $\sum_{d\le R}\prod_{\ell\mid d}g(\ell)/(\ell-g(\ell))$ with squarefree permitted support. Under the product weights for $\ell\le R^{1/10}$, the expectation of $\log d$ is $\sum g(\ell)\log\ell/\ell\le 3\log(R^{1/10})+O(1)$. Hence at least half of the whole Euler mass has $d\le R$. Mertens for the two fixed unit classes mod 3 gives the stated inverse bound. The restrictions on $\ell\mid mp$ introduce exactly the product loss displayed, up to an absolute constant.

The torus box with no coordinate in $(.51,.99)$ has volume $.52^K$, $K=1+\lfloor(G/2-12)/8\rfloor$. A nonnegative trigonometric polynomial majorizing this closed set can be chosen with mean at most $2(.52)^K$. Multiply it by the square of the Selberg weight. Each pair of divisor weights requires $g(d)$ progressions modulo $d=[d_1,d_2]\le R^2$. The preceding exponential-sum error on each progression is $O_G((U/d)x^{-c_{G,\eta}})$. The constant-term rounding error of size $O(1)$ is covered after reducing $c_{G,\eta}$, since $U/d\gg_G x^{\eta/2}$. The sum of their absolute coefficients costs only a logarithmic factor because
$$
 \sum_{d_1,d_2\le R}\frac{g([d_1,d_2])}{[d_1,d_2]}\le\prod_{\ell\le R}(1+9/\ell)\ll(\log R)^9.
$$
This retention of the factor $1/d$ prevents the high derivative order from forcing the sieve level to be exponentially small in $G$. The main contribution per root class is therefore at most a constant times $.52^K U(\log R)^{-2}\prod_{\ell\mid mp}(1+C/\ell)$, plus a total error $O_G(Ux^{-c'_{G,\eta}})$ per class.

Finally $\nu(m)$ is multiplicative, with $\nu(\ell^j)=1+\chi_{-3}(\ell)$ at every $\ell\nmid6$ and $j\ge1$. Its factors at 2 and 3 are bounded (there are no roots at 2, and the ramified root mod 3 has no lift to 9). Its Euler product gives
$$
 \sum_{m\le Cx}\frac{\nu(m)}m\prod_{\ell\mid m}(1+C'/\ell)\ll\log x,
$$
again by the fixed progressions mod 3. Summing over $m$ and dividing by the prime count $\sim |J|x^u/(u\log x)$ cancels the rectangle width. The bound is uniform in $p$, and summing it over all rectangle primes $p$ proves the proposition for each sign. The deterministic threshold can use the signed result with a smaller exponent $\epsilon'$ so that $H^{5/6+\epsilon'}\le x^{5/3+\epsilon}$ eventually.
