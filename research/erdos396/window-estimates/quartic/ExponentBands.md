# Large prime factors of the four remaining quadratics

Let $X<a\le 2X$ with $a\equiv4981\pmod {1088640}$. After the [quartic-window calculation](LandQuadraticRange.md), the remaining large-prime tests on this parameter family are supported on four quadratics. Up to the fixed factor 36 their numerators are

$$
 a^2+479,\quad a^2+1991,\quad (a+18)^2+839,\quad (a-18)^2+839 .
$$

**Proposition.** The upper limiting mean number of incident primes with $\log p/\log X$ in a finite union $J\subset[1,2]$ of intervals is $O(|J|)$, with a fixed constant for these four polynomials and this progression. This bound applies to every incident prime, including every deficient one. Consequently every weak limit of the four counting measures on $[1,2]$ has bounded density there. One can remove small fixed neighborhoods of any finite list of critical exponents at arbitrarily small cost in the proportion of parameters. The same holds for a fixed compact null set by a finite cover.

The constant in this argument includes the modulus of the parameter progression. The proposition provides a way to discard thin exponent bands. A positive lower bound on simultaneous survival throughout the remaining intervals is a separate requirement for infinitely many complete four-site witnesses.

## A uniform dyadic estimate

It suffices to count all integers in place of the progression and absorb its fixed modulus in the constant. Let $h\in\{479,1991,839\}$, all square-free, with $1991=11\cdot181$, fix the shift, and write $u=a,a+18$ or $a-18$. For every $X\le P\le X^2$ we claim

$$
 \sum_{P<p\le2P}\#\{X<a\le2X:p\mid u^2+h\}\ll_h X/\log X .
$$

A bounded number of smooth nonnegative majorants, at scales $K\asymp P$, cover the prime interval with support in $1<k/K<2$. Take the input height $Y=10X$ and a fixed smooth nonnegative function supported in $[-1,1]$, at least one on the relevant $u/Y$-interval. Then $K<Y^2$. For each integral modulus $k$, denote the weighted root count by $A_k$, its weighted model by $M_k=Y\widehat\psi(0)\rho_h(k)/k$, and the modulus weight by $w(k/K)$. Here $\rho_h(k)=\#\{u\bmod k:u^2+h\equiv0\pmod k\}$. For some fixed $c>0$, uniformly in those scales,

$$
 \sum_{d\le X^{1/8}}\left|\sum_{d\mid k}w(k/K)(A_k-M_k)\right|\ll_h X^{1-c}.
$$

This is Corollary 7.1 with a fixed small positive margin below its exponent $1/2$, spectral parameter $\theta<1/2$, and an adequately small positive epsilon. The shifts disappear by using the variable $u$. The weights and the three discriminants are fixed. [Grimmelt and Merikoski, Corollary 7.1](https://arxiv.org/html/2505.00493v2#S7)

Sieve out unramified primes $\ell\le z=X^{1/512}$ from $k$. Use Selberg square weights $\lambda_d$ supported on square-free $d\le R=X^{1/16}$ with prime factors in the sieve, and $\lambda_1=1$. For a prime $k\ge X$ the square $(\sum_{d\mid k}\lambda_d)^2$ equals one. The minimizing weights have $|\lambda_d|\le1$. Expanding the square incurs $X^{o(1)}$ coefficients on least common multiples at most $R^2$, so the preceding estimate replaces $A_k$ by $M_k$ at cost $O(X^{1-c+o(1)})$.

For completeness the weighted model has a one-dimensional sieve. If $d$ is square-free and prime to $2h$, the smoothed sum satisfies

$$
 \sum_{d\mid k}\frac{\rho_h(k)}{k}w(k/K)
 =c_hw_0 g(d)+O_{h,w,\epsilon}(K^{-1/4} d^{-3/4+\epsilon}),
 \quad w_0=\int_0^\infty w(t)\,dt/t.
$$

The function $g$ is multiplicative on square-free integers. At a split prime $g(\ell)=2/(\ell+1)$. It vanishes at inert primes. To verify the formula, $\sum\rho_h(k)k^{-s}=\zeta(s)L(s,\chi)/\zeta(2s)$ up to the finitely many factors at $2h$, for the quadratic character of $\mathbb Q(\sqrt{-h})$. Those local root counts are bounded independently of the power of the prime, and the correction factors are bounded on $\Re s\ge3/4$. Restriction to multiples of a good split prime inserts $2/(\ell^s+1)$. An inert divisor makes the series zero. Thus the added product is $O_\epsilon(d^{-3/4+\epsilon})$ on the line $\Re s=3/4$. Mellin inversion there, taking the pole at 1, gives the formula by rapid decay of the fixed smooth weight. The constant $c_h>0$ is the unrestricted residue. The model errors for the square of the weights total $O(X K^{-1/4}R^{1/2+o(1)})=o(X/\log X)$.

The remaining Selberg quadratic form $\sum_{d,e}\lambda_d\lambda_e g([d,e])$ has minimum $1/G(R)$, where $G(R)$ sums $\prod_{\ell\mid d} g(\ell)/(1-g(\ell))$ over the eligible square-free $d\le R$. Primes with $g(\ell)=0$ may be omitted. The unrestricted product is $\asymp_h\log z$ by the fixed-character Mertens theorem. Under its normalized product weights, the expected $\log d$ is $\sum_{\ell\le z}g(\ell)\log\ell\le(2+o(1))\log z$. Markov's inequality leaves at least half the weight at $d\le R$. This proves the claimed dyadic bound.

Finally at most $O(|J|\log X+\#\text{intervals})$ dyadic boxes meet $J$. Divide by the number of parameters, which is $X/1088640+O(1)$, and take the upper limit. The bound for finite unions follows. To obtain absolute continuity of subsequential weak limits, apply the bound to open intervals, then use disjoint open-interval decompositions and regularity of finite Borel measures.
