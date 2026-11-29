# Consecutive divisors of their central binomial coefficients

Research note for Erdős problem 396, November 29, 2026. Contributed under the GitHub account kaleidoKurt using Codex and GPT-6.2 Astra.

Put $C_m=\binom{2m}{m}$ and write $G(m)$ for the indicator of $m\mid C_m$. The set of positive integers $m$ for which $G(m)=G(m+1)=1$ has **positive lower natural density**. Consequently $n(n-1)\mid C_n$ on a set of positive lower natural density. The same holds for the factorial condition $((a+2)!)^2\mid(2a)!$.

The qualitative result uses published theorems of Ford–Konyagin and Teräväinen. Using the two-site ordinary prime-bin law from a September 2026 preprint gives the explicit bound

$$
\liminf_{X\to\infty}\frac1X\sum_{m\le X}G(m)G(m+1)
\ \ge\ 3.4\cdot 10^{-8}\rho(29),
$$

where $\rho$ is the Dickman function. The contribution here is a carry estimate at a shifted integer conditioned on smoothness at the first integer, and a choice of two prime ranges that makes the resulting lower bound strictly positive. The argument below is a mathematical proof for review. The complete analytic argument has not passed the Left to Solve Lean checker. Earlier work obtained infinite families of successful factorial windows on quadratic sequences, including length three. Those results count a sparse sequence of parameters. [Ford and Konyagin](https://arxiv.org/abs/1909.03903) · [Teräväinen](https://doi.org/10.1017/fms.2018.10) · [Ordinary two-site bin law](https://github.com/openai/math/blob/main/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026/build/sections/distribution.tex) · [Johan Land's quadratic construction](https://github.com/beetree/math_erdos_727/blob/2c0f2bbbbba46f82011a232233bd0c852c197439/erdos_727_partial_proof.tex)

## 1. A smooth center and two distinguished divisors of its neighbor

Work at a large scale $X$. Write $S_X(m)$ for $P^+(m)\le X^{1/u}$, with $u=29$, and $K_X(N)$ for $P^+(N)\le X^{1/3}$. Define $P^+(1)=1$. Choose the two prime-exponent intervals

$$I=(0.075,0.079],\qquad J=(0.083,0.087].$$

For $N=m+1$, let $W_X(N)$ count pairs $(q,r)$ of prime divisors of $N$ with $\log q/\log X\in I$ and $\log r/\log X\in J$. Let $M=\int_I ds/s\int_J dt/t$. The bins are disjoint. If their counts are $a,b$, then $0.075a+0.083b\le\log N/\log X$. For $N\le 2X+1$ this gives $W_X=ab\le41$ for all sufficiently large $X$.

The two-site ordinary prime-bin theorem gives

$$
\lim_{X\to\infty} X^{-1}\sum_{m\le X} S_X(m)W_X(m+1)K_X(m+1)
=\rho(u)\int_I\int_J\rho(3(1-s-t))\,\frac{dt\,ds}{ts}.
\tag{1}
$$

Indeed, both factors are bounded functions of bin counts on a fixed rational mesh. The proof of the cited theorem factors any two such functions. Repeated macroscopic primes, counted with multiplicity in that theorem, affect a set of density zero by the square-divisor bound. In the right marginal, specify $q,r$ and count the smooth cofactor of $N=qrk$. Its scale is $X/(qr)$ and its smoothness cutoff is $X^{1/3}$. The ordinary one-dimensional smooth-number asymptotic gives the displayed Dickman factor. Uniformity on the compact range of $s,t$ follows by monotonic subdivision and continuity. Mertens' prime harmonic sum then gives (1). The right integral is at least $M\rho(2.526)$. [Bin-count factorization and marginals](https://raw.githubusercontent.com/openai/math/main/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026/build/sections/distribution.tex)

## 2. Joint carry coordinates below the product bound

Consider fixed affine forms $a_it+b_i$ with positive integer slopes. One form can receive several primes. Require distinct forms to have nonzero pairwise determinants. Give each labeled incidence a distinct prime $p_i$ in an exponent interval compactly inside $(1/(h_i+1),1/h_i)$. Write $z_i=\log p_i/\log X$. Suppose that the sum of the upper endpoints is strictly below 1. Over $t$ in a fixed subinterval $[\alpha X,\beta X]$ impose the divisibilities $p_i\mid a_it+b_i$. In the sum over these prime tuples and integers, the coordinates

$$\left\{\frac{a_it+b_i}{p_i^{j+1}}\right\},\qquad 1\le j<h_i,$$

have limiting joint Haar measure on their torus. Dividing counts by $X$, the total mass is $(\beta-\alpha)\prod_i\int dz_i/z_i$.

For frequency zero the Chinese remainder theorem gives $(\beta-\alpha)X/\prod p_i+O(1)$ per tuple. Its total error is $o(X)$ by the strict product bound. Fixed slope primes disappear as $X$ grows. Removing repeated primes from a product of reciprocal sums costs $o(1)$. Any moving prime shared between two distinct forms would divide their determinant.

For a nonzero Fourier mode choose an active prime $q\asymp Q$ in a dyadic box and fix the other primes, of product $P_0$. Along the CRT progression in $t$, the increment of the phase has the form

$$F(q)=Aq+aP_0\sum_{j\ge1}h'_j q^{-j}.$$

Here $A$ is independent of $q$, $a$ is the slope at the active incidence and the $h'_j$ are its fixed integral frequencies. The initial phase has absolute value one after exponentiation. Put $s=\min\{j:h'_j\ne0\}$, $T=X/(P_0Q)$, $C=P_0/Q^s$. The quantities $Q$, $T$ and $TC=X/Q^{s+1}$ are all larger than a fixed power of $X$. The last assertion uses the trimmed upper band endpoint and $s+1\le h_i$.

Choose $\epsilon>0$ below a quarter of the three power margins and let $U=\lfloor TX^{-\epsilon}\rfloor$. Outside $\|F(q)\|\le1/(4U)$ the geometric progression sum is $O(U)$. On the exceptional set the squared modulus of $\sum_{j=1}^U e^{2\pi i j F(q)}$ is $\gg U^2$. Sum this nonnegative majorant over **all integers** $q\asymp Q$ and expand. In the normalized majorant the diagonal and the differences $v\le UX^{-\epsilon}$ cost $O(1/U+X^{-\epsilon})$. For the larger differences $X^\delta\ll vC\ll X$ for a fixed $\delta>0$. Ford–Konyagin Lemma 3.2 applies to $vF(q)$, with leading inverse coefficient $vaP_0h'_s$ and unrestricted linear term. In their notation choose the size parameter $X^\gamma\le\min(Q^{1/2}, |vaP_0h'_s|/Q^s)$, with fixed $\gamma>0$. The higher coefficient ratios are fixed. The derivative index in that lemma stays bounded because $Q$ exceeds a fixed power of $X$ and $vC=O(X)$. Each normalized exponential sum thus saves a fixed power. The exceptional integers are $O(QX^{-\xi})$ for some $\xi>0$. On those the progression sum is $O(T)$.

The other prime variables have at most a constant times their product of dyadic scales many choices. Consequently each box contributes $o(X)$ with a power saving. The number of boxes is polylogarithmic, so Weyl's criterion gives the joint torus assertion. Subintervals of a dyadic prime box are covered by the same nonnegative exceptional-set bound. The argument holds for each fixed $\alpha,\beta$, including $\alpha=0$. [Ford–Konyagin, Lemma 3.2](https://arxiv.org/html/1909.03903v2#S3)

For $p\mid N$ in a trimmed band, Kummer's formula gives $p\nmid C_N$ exactly when all $h-1$ displayed coordinates lie below $1/2$. The lowest residue is zero and the levels above $p^h$ cannot carry because $p^{h+1}>2N$. Thus the conditional one-copy failure mass at exponent $z$ is $b(z)=2^{1-\lfloor1/z\rfloor}$.

## 3. Conditioning the failure count on the smooth center

Let $H_X(N)$ be a bounded count of labeled distinct prime tuples at $N$, on finitely many compact bands of positive exponent, with boundary-null carry tests. Suppose the upper exponents sum to less than $1/2$. If $\mu$ is its unrestricted mean from Section 2, then, for each fixed nonzero integer $h$,

$$
 X^{-1}\sum_{m\le X} S_X(m)\big(H_X(m+h)-\mu\big)\longrightarrow0 .
\tag{2}
$$

A finite number of nonpositive arguments can be omitted. For distinct fixed primes $a,b$, apply Section 2 to the two rows $at+h$ and $bt+h$. Their determinant is $h(a-b)\ne0$ and the combined exponent sum is less than one. The two marginals are $\mu$ and the joint mean is $\mu^2$ on every fixed subinterval. For $R_X=H_X-\mu$ this gives zero limiting covariance.

To prove (2), choose a finite set $\mathcal P$ of amplifier primes and put $\lambda=\sum_{p\in\mathcal P}1/p$. The periodic weight $\omega_{\mathcal P}(m)=\sum_{p\in\mathcal P}1_{p\mid m}$ has limiting mean $\lambda$ and variance at most $\lambda$. Replacing 1 in the average by $\omega_{\mathcal P}/\lambda$ costs at most $\|R_X\|_\infty/\sqrt{\lambda}+o(1)$. In the reweighted average put $m=pt$. For these fixed $p$ we have $S_X(pt)=S_X(t)$ for large $X$. Cauchy–Schwarz bounds the numerator by the square root of

$$
 X^{-1}\sum_{t\le X}\left|\sum_{p\in\mathcal P,\ pt\le X}R_X(pt+h)\right|^2 .
$$

Every off-diagonal tends to zero by the covariance statement on $t\le X/\max(a,b)$. The diagonal has limsup at most $\lambda\|R_X\|_\infty^2$. Divide by $\lambda$, let $X\to\infty$ with $\mathcal P$ fixed, then enlarge $\mathcal P$ so that $\lambda\to\infty$. This proves (2). The bound on $H_X$ is uniform in $X$ for fixed trimmed bands, since their primes divide an integer of order $X$.

The general deduction from the fixed-pair covariance hypothesis to (2), including the finite prime variance and the order of limits, has a standalone Lean 4.33.1 proof using Mathlib. The affine prime-tuple estimate in Section 2 is the separate arithmetic input. [Checked prime-dilation theorem](./ShiftedKatai.lean)

For the neighbor $N=m+1$ count one-copy failures up to $X^{1/3}$. First retain primes of exponent $z\ge\eta>0$, omitting short strips at the reciprocal-integer boundaries. Multiply by $W_X$. If the failed prime differs from both tags, the total upper exponent is at most $0.079+0.087+1/3<1/2$. Equation (2) gives at most $\rho(u)M T$, where

$$ T=\int_0^{1/3} b(z)\,\frac{dz}{z}
 =\sum_{j\ge3}2^{1-j}\log(1+1/j).$$

If the failed prime equals a tag, mark that tag in the two-prime tuple. These cases add at most $\rho(u)M(2^{-11}+2^{-10})$. Intersect the tag bins with single-height intervals before applying (2). The omitted boundary strips cost their vanishing unrestricted harmonic mass times a bound for the other counts at fixed $\eta$. A deficient full valuation can also occur through a repeated prime. Above $X^\eta$ the set where $p^2\mid N$ has density $o(1)$ by summing over $p\le\sqrt{X+1}$. Below $X^\eta$, Ford–Konyagin Proposition 1 bounds the probability of **any** full-valuation failure by $O(e^{-c/\eta})$. Its weight costs at most 41 times this bound. Take $X\to\infty$ before $\eta\downarrow0$. This argument only needs the indicator of the discarded exceptional event. [Small prime powers and Kummer tests](https://arxiv.org/html/1909.03903v2#S2)

At the center, the limiting proportion of all integers which are $X^{1/u}$-smooth and fail is at most $\rho(u)(u+1)2^{1-u}$ for integer $u\ge2$. To see the smooth restriction in the one-site marked law, use Ford–Konyagin's size-biased prime factors in the proof of Theorem 1. In their good finite-prime region include the inequalities $q_j\le X^{1/u}$ on every sampled factor. The unsampled remainder is below this threshold once their small cutoff is sufficiently small. Intersecting with these coordinate intervals preserves the bounded-section hypothesis of Proposition 3. The discarded boundary and remainder probabilities still tend to zero by their Lemma 5.3 and Proposition 1, taking the fixed-dimensional large-$X$ limit first. In the limiting stick decomposition the lengths $z_i$ sum to one and the smooth restriction is $\max z_i\le1/u$, of probability $\rho(u)$. Its boundary has probability zero. By the marked law the individual failure probability is $b(z_i)$. For $z\le1/u$ we have $b(z)\le(u+1)2^{1-u}z$, since $(j+1)2^{1-j}$ decreases for $j\ge u$. Summing over the parts proves the bound. [Ford–Konyagin, Proposition 3 and proof of Theorem 1](https://arxiv.org/html/1909.03903v2#S5)

## 4. Subtraction and positivity

On $K_X(N)$, every failure occurs among the primes just tested. Subtract the weighted neighbor losses from (1), bound $W_X$ by 41 on the survivors and remove the failed smooth centers. This gives ordinary lower density at least

$$
 \rho(29)\left[\frac{M}{41}\big(\rho(2.526)-T-2^{-11}-2^{-10}\big)-30\,2^{-28}\right].
\tag{3}
$$

The bracket exceeds $3.4\cdot10^{-8}$. The accompanying Python program proves the inequality with rational arithmetic. For $2\le u\le3$ it integrates $\rho(u)=1-\log u+\int_2^u\log(t-1)\,dt/t$ using lower rectangles. It encloses each logarithm by the positive series for $2\operatorname{arctanh}((x-1)/(x+1))$ and a geometric remainder. [Reproducible certificate](./bounds.py)

## 5. Positive lower natural density from published results alone

Fix any $\omega(X)\to\infty$ with $1\le\omega(X)\le\log(3X)$. Write $L_X$ for averaging over $X/\omega(X)\le n\le X$ with weight $1/(n\log\omega(X))$. Teräväinen's Theorem 1.4 applies at every fixed nonzero shift to real bounded multiplicative functions depending on $X$. Use $g_1=S_X$. For every fixed modulus $q$, its normalized mean on $[X,2X]$ in each residue class is $\rho(u)/q+o(1)$, as verified in his equations (4.1)–(4.2) with $z=0$. This supplies his uniformity assumption. For $0\le z,w\le1$, take $g_2=K_X z^{a}w^{b}$, where $a,b$ are the distinct prime counts in the two tag bins. Use $0^0=1$. All these functions are multiplicative. On the summation ranges the counts are uniformly bounded, say by 30. Bivariate Lagrange interpolation in $z,w$ expresses $abK_X$ as a fixed finite linear combination of these functions, by taking the mixed derivative at $(1,1)$. Teräväinen's theorem thus gives the right side of (1) for the localized logarithmic average, using the same smooth-cofactor calculation on $[X,2X]$. [Teräväinen, Theorem 1.4 and Section 4](https://arxiv.org/pdf/1710.01195)

For transferring the marked bounds, one can use moving cutoffs with scale equal to the argument. On any $[\alpha X,X]$ with fixed $\alpha>0$, moving an exponent boundary through a constant-ratio prime strip costs $o(1)$ by Mertens and the elementary progression count. The discarded initial segment has cost $O(\alpha)$ for bounded truncated weights. On $[Y,X]$, $Y=X/\omega(X)$, a change of a boundary at exponent $a$ requires a prime in $[(Y-O(1))^a,(X+O(1))^a]$, of harmonic mass $o(1)$ since $\log\omega=o(\log X)$. The sum of $1/n$ over one class modulo $p$ in this interval is $O((\log\omega)/p+1/Y)$. Summing the error over the strip and normalizing costs $O(X^{a-1}\omega/\log\omega)=o(1)$. Apply this first with fixed truncated prime bands. The small-prime exceptional set has the ordinary upper bound from Proposition 1. Partial summation takes an ordinary limiting mean to the same localized logarithmic mean, and takes an upper bound on nonnegative ordinary means to the same logarithmic upper bound. Boundary terms cost $O(1/\log\omega)$. Then remove the truncations. The subtraction in Section 4 gives $\liminf L_X(G(n)G(n+h))\ge3.4\cdot10^{-8}\rho(29)$ for **every fixed nonzero integer $h$**.

If the ordinary lower density at that $h$ were zero, choose $X_j\to\infty$ with ordinary proportions $d_j\to0$. At those endpoints set $\omega(X_j)=\min(d_j^{-1/2},\sqrt{\log(3X_j)})$, taking $0^{-1/2}=\infty$. Set $\omega(X)=\sqrt{\log(3X)}$ elsewhere for large $X$. This is an admissible diverging function. The localized logarithmic mean on this sequence is at most $d_j\omega(X_j)/\log\omega(X_j)\to0$, a contradiction. This proves the qualitative ordinary result for each $h$ with the published binary theorem. The explicit ordinary **lower** bound (3) at shift one uses the September 2026 ordinary law. [Teräväinen's lower-density argument, equations (4.12)–(4.13)](https://arxiv.org/pdf/1710.01195#page=25)

## 6. Relation to the original conjectures

Suppose $m\mid C_m$ and $m+1\mid C_{m+1}$. Since $(m+1)C_{m+1}=2(2m+1)C_m$ and $\gcd(m,m+1)=1$, both coprime factors divide $C_{m+1}$. Hence $m(m+1)\mid C_{m+1}$ pointwise.

For the factorial consequence put $a=m-1$. Given any prime $p>4$, at most one of $a+1,a+2$ is divisible by $p$. Iterating the same binomial recurrence from $a$ to that multiple $t$ gives $v_p(C_a)=v_p(C_t)+v_p(t)$: all intervening numerator factors $2(2j-1)$ are units modulo $p$, as are all denominator factors except $t$. Thus $2v_p((a+1)(a+2))\le v_p(C_a)$. For $p=2,3$, the valuations of the two factors are bounded in probability by counting progressions modulo $p^k$. Meanwhile $v_p(C_a)$ tends to infinity in probability by counting base-$p$ digits that generate a carry. The finite-prime exceptional set has density zero. The resulting divisibility $[(a+1)(a+2)]^2\mid C_a$ is equivalent to $((a+2)!)^2\mid(2a)!$. [Pomerance's binomial comparison](https://www.math.dartmouth.edu/~carlp/catalan5.pdf) · [Prior density comparison for factorial and descending windows](https://erdosproblems.ai/wiki/theory/number_theory/L23_central_binomial_product_density)

## 7. What the argument proves for 18 consecutive integers

There is a set of $m$ of lower natural density at least $10^{-18}\rho(80)>0$ on which $G(m)=G(m+1)=1$ and **every** prime $p\le(m+j)^{0.1075}$ supplies the full valuation required at $m+j$, simultaneously for $2\le j\le17$. With just one additional site $m+2$, the exponent can be raised to $0.171$. These numerical ordinary-density bounds use the ordinary bin law in Section 1.

Take $u=80$ and put three tags at $m+1$, in the intervals $(.05499,.05500]$, $(.05549,.05550]$ and $(.05614,.05615]$. Their upper endpoints sum to $.16665<1/6$. Write $M_3$ for the product of the three prime harmonic masses. Their multiplicity is at most 216, since at most 18 such prime divisors fit and $abc\le((a+b+c)/3)^3$. In the normalized count divided by $\rho(80)M_3$, the tagged cube-root-smooth mass minus its own failure cost is at least

$$
 B=\rho(3(1-.16662))-T-1/32768>0.0104.
$$

For an additional site $m+d$, where $d$ is a fixed integer different from 0 and 1, denote its failure cost through exponent $e$ by $T(e)=\int_0^e b(z)\,dz/z$. If $.16665+e<1/2$, equation (2) applies to the product of the three tags at $m+1$ and a marked prime at $m+d$. In its two-dilate proof the four rows are $at+1,at+d,bt+1,bt+d$. Distinct amplifier primes $a,b>\max(2,|d|)$ make all pairwise determinants nonzero. The same CRT proof gives the normalized loss $T(e)$ in the limit of truncated bands. The indicator of any discarded small-prime failure again tends to zero in upper density as the truncation is removed. Thus subtract $T(e)$ once per additional site. The lower density divided by $\rho(80)$ is at least

$$
 \frac{M_3}{216}\bigl(B-\textstyle\sum_d T(e_d)\bigr)-81\,2^{-79}.
$$

Exact rational lower bounds for this expression exceed $6.69\cdot10^{-18}$ for $d=2,e=.171$ and $1.09\cdot10^{-17}$ for $d=2,\ldots,17,e=.1075$. [Window bounds and prime ranges](./window_bounds.py)

Erdős 396 asks for a successful descending product at every width. Our density estimate leaves primes above the stated cutoff at the last sixteen positions uncontrolled. Independently, Salofe supplied an explicit 18-term witness, $n=70{,}020{,}105{,}129{,}170{,}771{,}310{,}930{,}252$. Left to Solve merged the certificate on November 29, 2026 at 05:31 UTC. This settles the finite base case. On the registered route the induction from width 18 remains open. [Salofe's width-18 proof](https://github.com/lefttosolve2/open-math-agents/pull/58665) · [Erdős 396](https://www.erdosproblems.com/396)
