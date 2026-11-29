# How often a long window passes the prime tests

Let $C_n=\binom{2n}{n}$. Write $D_L$ for the upper natural density of positive integers $n\ge L$ for which $n(n-1)\cdots(n-L+1)\mid C_n$. A failed prime test at a site $t$ means $v_p(t)>v_p(C_t)$. All logarithms below are natural unless the base is displayed.

**Full windows.** For $y=\log L$, the arithmetic moment calculation gives
$$
 D_L\ \le\ \exp\!\left(-\frac{y^2}{8\log2}
            +\frac{3y\log y}{8\log2}+O(y)\right).
$$
The same upper bound holds for strings of $L$ integers each dividing its own central binomial coefficient, for the factorial-square condition $((a+L)!)^2\mid (2a)!$, and for relative upper density in any fixed residue class. Even the weaker condition that every prime larger than a fixed $B$ dividing a site produces one carry satisfies this bound. One can choose $B$ and the modulus after fixing $L$, before letting the height tend to infinity. This is an upper bound on how frequent successful starts can be. The existence of an individual start for every $L$ remains open. [Full multiband calculation](MultibandWindowBound.md)

For example, the explicit finite kernel bounds the successful fraction by 0.046349788 at length 50 and by 0.000406633 at length 1,000. For any fixed $A>0$ the upper density is eventually smaller than $L^{-A}$. This restricts the denominator in a cofinal counting proof. For the registered fifth reduction, if its finite inequality holds at arbitrarily large $T$ for fixed $B,L$, its digit-sieve step supplies a relative surviving proportion of at least $L/B$. The multiband estimate $D\le1/K_L$ applied to the weaker one-carry condition therefore forces $B\ge L K_L$. The exact registered statement requires a single successful finite height. [Registered estimate](https://lefttosolve.com/p/Erdos396.erdos_396.R5.H3) · [Finite rational checks](charlier.py)

**Primes through a moving threshold.** Let $Z$ count failed site-prime pairs with $p\le X^{1/r}$ in a span of $L$ sites, with starts up to $X$. Define
$$
 T(r)=\sum_{h\ge r}2^{1-h}\log(1+1/h)
       \sim \frac{4}{r2^r}.
$$
At any fixed $r\ge2,L$, the first $r$ factorial moments converge to those of a Poisson variable of mean $\mu=LT(r)$. Suppose now that $r$ increases and $LT(r)\to\lambda$, keeping the limit in $X$ first for each pair. Both limiting proportions of windows with *all* prime tests through $X^{1/r}$ passing tend to $e^{-\lambda}$. For example, $L\sim r2^r/4$ yields $e^{-1}$. An explicit polynomial below the zero indicator extends the relative estimate $e^{-\mu}(1+o(1))$ to $\limsup\mu/r<1/2$, even when $\mu\to\infty$. No prescribed rate for $r$ growing with $X$ is required or obtained. [Critical-window law and arithmetic hypotheses](CriticalWindow.md) · [Fixed-window factorial moments](WindowMoments.md)

Here is the argument for the full-run estimate. In the band $X^{1/(h+1)}<p<X^{1/h}$, a prime dividing a site gives no carry with marked harmonic mass $2^{1-h}\log(1+1/h)$. For joint marked counts at different sites or primes, the Chinese remainder theorem and a Fourier estimate give their Poisson mixed moments when the sum of the upper exponents is at most one. At equality, trim first and take a limit. For $p>2L$, the ratio between the central binomial at a site divisible by $p$ and that at the right endpoint is a $p$-adic unit. For the square condition, moving from the anchor to that site instead subtracts exactly $v_p(t)$ from the valuation. Both conditions exclude every marked failure. Restricting to a fixed progression changes the normalization by its modulus. [Proof of the marked joint law](WindowMoments.md) · [Ford and Konyagin's one-site marked prime law](https://arxiv.org/abs/1909.03903)

For a Poisson variable $Y$, define $P_j$ by $e^{-\mu z}(1+z)^Y=\sum P_j(Y)z^j/j!$. Taking the expectation of the product of two generating functions gives $e^{\mu zw}$. The squared norm of $P_j$ is therefore $j!\mu^j$, and $P_j(0)=(-\mu)^j$. Use products of these polynomials in separate prime bands, allowing index vectors $\alpha$ with $\sum_h\alpha_h/h\le1/2$. Their pairwise inner products use only the known arithmetic moments. The polynomial of least squared norm in this space with value one at zero has norm squared $1/K_L$, where
$$
 K_L=\sum_{\sum_h\alpha_h/h\le1/2}
       \prod_h\frac{(L2^{1-h}\log(1+1/h))^{\alpha_h}}{\alpha_h!}.
$$
Its square majorizes the zero indicator. Keeping even a single band $h=2m$, $m\sim y/(4\log2)$, gives the leading negative quadratic term in the exponent. Pairing bands near $h=y/(2\log2)$, followed by an exponential tilt for a matching estimate on $K_L$, gives the displayed second term. The resulting asymptotic describes this kernel. Equal-order upper and lower estimates for the true density would require further information. [Details](MultibandWindowBound.md) · [Lean proof of the finite Gram inequality](FiniteKernel.lean) · [Charlier polynomials](https://dlmf.nist.gov/18.19)

These are conventional proofs. Lean checks the finite polynomial inequalities, the exact bounded-prime theorem and the fixed-offset transfer used here. The analytic density limits have not been formalized. The direct public proof of the bounded-prime theorem is credited to @kaleidoKurt. [Merged registered proof](https://github.com/lefttosolve2/open-math-agents/pull/60489)
