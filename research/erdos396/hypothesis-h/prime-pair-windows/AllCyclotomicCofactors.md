# Small complementary divisors in every cyclotomic factor

Use the prime rectangles from the middle-site proof. Write $G=165^t$, $\theta=1/(G+1)$, $u=1-\theta$, $p\asymp_G x^\theta$, $q\asymp_G x^u$, $z=1+2pq\asymp x$, $X=z^G$, and $W=(X-1)X(X+1)$. The ordinary target is $W\mid\binom{2(X+1)}{X+1}$ and the square target is $W^2\mid\binom{2(X-2)}{X-2}$. A prime passes when both required valuations hold. Fix $G$ before sending $x\to\infty$.

**Theorem.** On a positive proportion of the rectangle, simultaneously with the complete middle, both linear factors, and the previously established uniform lower range, every prime $r$ of every nonlinear cyclotomic factor $H(z)$ of degree $d$ passes whenever

$$
                   H(z)/r\le x^{u-\eta}.
$$

Here $0<\eta\le 1/10$ may be fixed, or one may take $\eta=1/G$, with $t$ sufficiently large. Equivalently the conclusion includes every such row prime $r\ge x^{d-u+\eta}$ after the immaterial bounded factor between $H(z)$ and $x^d$ is accounted for. The estimates below admit such fixed multiplicative factors in the cofactor cutoff directly. All $G$-dependent statements are asymptotic; this argument gives no effective first $t$. It controls additional outer prime factors and still leaves intermediate ranges open.

## Reducing the number of different polynomials

For $h\mid G,\ h>1$, the factors are $H=\Phi_h,\Phi_{2h}$. Write $a=\mathrm{rad}(h)$, $v=h/a$, $d=\phi(a)v$. The earlier exact negative remainders cover $r>H(z)^{1-\delta_a+\epsilon}$ at every fixed $\epsilon>0$. These are the margins on the full signed inputs. The following table multiplies those prior exponents by the appropriate squarefree degree.

| $a$ | $\phi(a)$ | $\delta_a$ | $\phi(a)\delta_a$ |
|---:|---:|---:|---:|
| 3 | 2 | 1/6 | 1/3 |
| 5 | 4 | 1/20 | 1/5 |
| 11 | 10 | 1/110 | 1/11 |
| 15 | 8 | 1/24 | 1/3 |
| 33 | 20 | 1/12 | 5/3 |
| 55 | 40 | 1/200 | 1/5 |
| 165 | 80 | 1/160 | 1/2 |

If $d\delta_a\ge1$, the preceding deterministic statement already covers every cofactor $m=H(z)/r\ll_G x^{u-\eta}$. Choose $\epsilon>0$ with $d\epsilon<1-u+\eta$. At each fixed $G$ there are only finitely many rows, so their eventual thresholds can be met together. Every $v>1$ has a prime factor belonging to $a$; the table then gives $d\delta_a\ge1$. The $a=33$ base row is also covered. The only remaining possibilities are two signs for each of

$$
                         h=3,\ 5,\ 11,\ 15,\ 55,\ 165 .
$$

These are twelve fixed polynomials, of degrees at most 80, independent of $G$. On each use the earlier remainder once more, now choosing $\epsilon$ so that $d(\delta_a-\epsilon)>1/20$. In the genuinely untreated range it suffices to work with $x^{1/20}\le m\ll_G x^{u-\eta}$. This lower bound on the complementary divisor is important: without it the following phases need not oscillate. No sieve constant depending on a growing cyclotomic degree is used.

## The level phases on a divisor class

Throughout the switched range $r=H(z)/m\gg_G x^{d-u+\eta}$ exceeds $H(z)^{1/2}$ by a positive power. Consequently $r$ occurs exactly once in that factor. It exceeds $2G$ and is the unique incident factor of $X-1$ or $X+1$, by separability of $Z^{2G}-1$ modulo $r$. A mark $\{X/r^j\}\in(.51,.99)$ at any $j\ge2$ is retained at both shifted inputs. At $X-2$ the additional level-one carry follows from residue $-1$ or $-3$ modulo $r$.

Each of the twelve factors is odd on odd $z$. Also $p\nmid H(z)$ for sufficiently large $x$, as $z\equiv1\bmod p$ and the nonzero integer $H(1)$ is fixed. For fixed $p,m$, choose one of $\nu_H(m)$ roots of $H(1+2p q_0)\equiv0\bmod m$. This root count is the ordinary polynomial root count, since $2p$ is invertible modulo $m$. Put $q=q_0+mv$. The $v$-interval has length $U=|J|x^u/m\gg_G x^\eta$. Drop the original upper and lower restrictions on $H(z)/m$ inside this interval whenever doing so increases an upper bound.

Use integer levels

$$
  G/d<j\le G/(d-1/40).
$$

Their number $K$ is at least $G/256000-2$ for every one of the twelve polynomials. For sufficiently large $G$ they are all at least 2. Each phase is exactly

$$
                   f_j(z)=m^jz^G/H(z)^j .
$$

Since $s_j=dj-G$ is strictly positive, $f_j(z)=m^j z^{-s_j}(1+O_G(1/z))$ with termwise differentiable asymptotic expansion to every fixed order. No polynomial part or sign assumption on a leading Laurent coefficient is necessary. On fixing any extra sieve progression $v=v_0+e w$, $e\le R^2,\ R=x^{\eta/10}$, the length $N\asymp U/e\gg_G x^{.8\eta}$ and $dz/dw=2pme\asymp_G x/N$. Hence for each fixed derivative order $D$,

$$
   |(d/dw)^D f_j(z(w))|\asymp_{G,D} Y_j N^{-D},\qquad
                       Y_j=m^j x^{G-dj}.
$$

There are no zeros in the leading derivative of the negative power. Uniformly for these cofactors $Y_j\gg_G x^{G/(40d)}$ and $Y_j\ll_G x^{G+1}$. Indeed the lower exponent at $m=x^{1/20}$ is minimized at the largest $j$ and is at least $G/(40(d-1/40))$. Consecutive amplitudes have ratio $m/x^d$, which tends to zero by a power independent of $m$. In any fixed nonzero Fourier combination the smallest active index dominates after every fixed number of differentiations. Choose $D\ge3$ large enough in terms of $G,\eta$ that $Y_j/N^D\ll_G x^{-\epsilon_{G,\eta}}$. The derivative bound, with an arbitrarily small fixed epsilon loss, now gives $O_{G,\eta}(N x^{-\epsilon'_{G,\eta}})$ for the exponential sum on the progression. There is no need for either power-saving exponent to be uniform in $G$. [Heath-Brown, Theorem 1](https://arxiv.org/pdf/1601.04493)

Lebesgue measure of the set without any of these $K$ marks is $.52^K$. Majorize its indicator by a fixed nonnegative trigonometric polynomial of integral at most $2(.52)^K$, using continuity off a finite union of coordinate hyperplanes and uniform trigonometric approximation. Constants and frequencies may depend on $G$.

## Counting the two prime conditions

The two tested integer values on this progression are $q_0+mv$ and $H(1+2p(q_0+mv))/m$. For any prime $\ell$ outside the fixed exceptional primes, and not dividing $mp$, the fraction of excluded classes for their primality is $g_H(\ell)/\ell$, where $g_H(\ell)=1+\nu_H(\ell)$. The linear class and the polynomial roots are disjoint since $H(1)\ne0\bmod\ell$. For $H=\Phi_n$ the modulus $n$ is fixed, and

$$
 \nu_H(\ell)=d\,{\bf1}_{\ell\equiv1\bmod n},\qquad d=\phi(n),\quad \ell\nmid n .
$$

Thus $\sum_{\ell\le y} \nu_H(\ell)/\ell=\log\log y+O_H(1)$ by Mertens in fixed progressions. The combined sieve has dimension two. Omit all $\ell\le2d+2$, all primes of $n H(1)$, and primes dividing $mp$. The missing fixed factors cost constants for this finite set of polynomials. A Selberg upper-bound sieve of radius $R$ gives the main quadratic form

$$
  \ll_H (\log R)^{-2}\prod_{\ell\mid mp}(1+C_H/\ell).
$$

For a direct proof, in the Euler product for the Selberg denominator use only primes up to $R^{1/(4(d+2))}$. The expectation of the logarithm of the squarefree index under these product weights is $\sum g_H(\ell)\log\ell/\ell<(\log R)/2$ for large $R$. Thus a fixed part of the product belongs to indices $\le R$. The dimension-two product estimate gives the asserted bound. The weighted factor at the single prime $p\to\infty$ is harmless.

Multiply the polynomial majorant by the nonnegative prime sieve square. On each class modulo $e=[e_1,e_2]\le R^2$, retain the full factor $N\asymp U/e$ in the derivative estimate. Rounding of the constant mode costs $O(1)$ on each such class and is absorbed by decreasing the power saving, since $U/e\gg_G x^{.8\eta}$. The sum of the absolute errors therefore costs only $\prod_{\ell\le R}(1+3g_H(\ell)/\ell)\ll_H(\log R)^{O_H(1)}$ in addition to $U x^{-\epsilon'_{G,\eta}}$. The resulting upper bound per original root class is

$$
 \ll_H (.52)^K\, \frac{U}{(\log R)^2}\prod_{\ell\mid mp}(1+C_H/\ell)
          + O_{G,\eta}(Ux^{-\epsilon''_{G,\eta}}).
$$

Finally $\nu_H(m)$ is multiplicative. At every unramified prime all roots lift uniquely, so $\nu_H(\ell^j)=\nu_H(\ell)$ for all positive $j$. The finitely many bad primes also have $\sum_{j\ge1}\nu_H(\ell^j)/\ell^j<\infty$. One justification is that $H$ is separable in characteristic zero. For large powers, approximate roots lie, by compactness of $\mathbb Z_\ell$, in neighborhoods of the finitely many actual $\ell$-adic roots. At each root the valuation of the derivative is a finite fixed integer, so linearization on a sufficiently small ball gives a bounded number of residue roots at every higher power. Hence the Euler product gives

$$
 \sum_{m\le C_Gx}\frac{\nu_H(m)}m\prod_{\ell\mid m}(1+C_H/\ell)
 \ll_H\log(C_G x).
$$

Summing the prime-sieve estimate over all $m$ and their original root classes, then dividing by the $q$-interval prime count $\sim |J|x^u/(u\log x)$, leaves $O_H(\eta^{-2}(.52)^K)$ in upper limiting relative loss for each $p$, uniformly there. The interval width cancels. The same relative bound holds after summing the prime $p$. Summing twelve fixed rows and using the count of marks gives $O(\eta^{-2}e^{-cG})$ for an absolute $c>0$. For $\eta=1/G$ this tends to zero. It may therefore be subtracted from the same positive lower smooth-base fraction as all prior $o_G(1)$ carry losses. The conclusion is simultaneous on one set of pairs.

## Remaining factors

Let $b=(G/(G+1))^2$ denote the previously proved lower-range exponent. Each nonlinear row's remaining candidate prime factors lie above $x^b$ and below both the switched threshold $O_G(x^{d-u+\eta})$ and the earlier deterministic threshold $H(z)^{1-\delta_a+\epsilon}$. In the two quadratic rows the gap around the size of $z$ is especially narrow. For higher degree there can still be a wide interval. This theorem gives no all-primes result in those intervals and does not establish either full three-site divisibility.
