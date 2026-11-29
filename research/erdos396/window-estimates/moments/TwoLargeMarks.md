# Two assigned large-prime carries at consecutive integers

Fix $1/3<a<b<1/2$ and $1/3<c<d<1/2$. Put $I=(X^a,X^b]$, $J=(X^c,X^d]$, $\beta=\max(b,d)$, $\sigma=1-2\beta$, and let $L(I)=\sum_{p\in I}1/p$, summing over primes. Write $C_n=\binom{2n}{n}$.

For primes $p\in I,\ q\in J$ and $1\le n<X$ with $p\mid n,\ q\mid n+1$, give each such triple unit weight. For any axis-parallel rectangle $D$ of the two-dimensional unit torus,

$$
 \#\{(n,p,q):(\{n/p^2\},\{(n+1)/q^2\})\in D\}
 = |D|\,X L(I)L(J)+O_{a,b,c,d}(X^{1-\sigma/9}).                  \tag{1}
$$

In particular each of the four specified pass/fail combinations at $p,q$ has limiting normalized count $\log(b/a)\log(d/c)/4$. Kummer's theorem identifies pass with a coordinate in $[1/2,1)$. Indeed $p\mid n$ excludes a carry in the first digit and $p^3>2X$ excludes every power above $p^2$. Passing also ensures $p^2\nmid n$. The same statements apply to $q,n+1$. For all sufficiently large $X$ each site has at most two prime factors in its assigned band. Thus any one prescribed combination occurs at some assigned pair for a set of starts of lower density at least $\log(b/a)\log(d/c)/16$. The other prime divisors of these integers have yet to be tested. [Kummer in this arithmetic setting](https://arxiv.org/abs/1909.03903)

## Proof of the discrepancy bound

The case $p=q$ cannot occur for consecutive integers. Split both prime intervals into dyadic boxes, intersecting the boxes with the requested bounds. For $p\ne q$ the divisibility conditions select one residue modulo $pq$, with $X/(pq)+O(1)$ choices for $n$. At nonzero integer frequency $(h,k)$ with $\max(|h|,|k|)\le H$, the phase on this progression changes by

$$
  \omega=hq/p+kp/q
$$

at each step. The initial phase has absolute value one. By swapping the two primes and frequency labels if necessary, take $p\asymp P,\ q\asymp Q,\ P\le Q$. Let $T=X/(PQ)$, $R=Q/P\ge1$ and $\tau=P/\sqrt X$. The geometric sum at $\|\omega\|>\tau$ is $O(1/\tau)=O(TQ/\sqrt X)$. There are $O(PQ)$ pairs, even if one includes composite integers in this upper bound.

For fixed $p$, write $z=q/p$, so $z\asymp R$. Resonance means $|hz+k/z-m|\le\tau$ for an integer $m$. If $h\ne0$, there are $O(HR)$ candidate $m$. For each, $|hz^2-mz+k|\ll\tau R$ puts $z$ within $O(\sqrt{\tau R})$ of one of its two complex roots, since $|h|\ge1$. Projecting onto the real line gives at most two intervals of this length. The resonant integer $q$'s for this $p$ therefore number

$$
 \ll HR(1+P\sqrt{\tau R})=O\!\left(HQ[1/P+\sqrt{Q/\sqrt X}]\right). \tag{2}
$$

If $h=0$, then $k\ne0$, and $m=0$ is impossible since $|k|p/q\gg P/Q>\tau$ eventually. Any remaining $m$ satisfies $|kp-mq|\le 2\tau Q$, giving an interval of length at most $4\tau Q$, and there are $O(H)$ possible $m$. This gives (2) again. The progression length is $O(T)$ on the resonant pairs. Together the two regions yield the following bound for the sum of absolute progression exponential sums in this box:

$$
 \ll X\left[Q/\sqrt X+H\{\sqrt{Q/\sqrt X}+1/P\}\right].
$$

Since $Q\ll X^\beta$, $P\gg X^{\min(a,c)}$, this is $O(HX^{1-\sigma/4})$. There are $O((\log X)^2)$ boxes. The zero-frequency mass is $XL(I)L(J)+O(X^{2\beta}+X^{1-\min(a,c)})$, using $O(1)$ per residue class and subtracting the diagonal harmonic weight $X\sum_{p\in I\cap J}1/p^2$. In particular it is $O(X)$.

Use the two-dimensional Erdős–Turán–Koksma inequality with $H=\lfloor X^{\sigma/8}\rfloor$. The reciprocal frequency weights sum to $O((\log(2H))^2)$. The total discrepancy is $O(X/H+HX^{1-\sigma/4}(\log X)^4)=O(X^{1-\sigma/9})$. This last, slightly weaker exponent absorbs the logarithms. The finite harmonic sums in (1) give an effective main term. Mertens' theorem gives their limits. [Multidimensional discrepancy inequality, formula (9)](https://doi.org/10.1016/j.aim.2021.107776)

## When both assigned primes are the largest

Take $I=J=(X^{48/100},X^{49/100}]$ and $\lambda=\log(49/48)$. There is a set of starts of lower density at least

$$
 \lambda^2\,[1/4-2\log(52/47)]>\frac{7}{188\cdot49^2}>0            \tag{3}
$$

for which both $n,n+1$ have exactly one prime greater than $X^{47/100}$ at their respective sites. Each is in $I$ and divides its own site's central binomial coefficient.

To prove this, let $A_m$ count the primes in $I$ dividing $m$, and $Z_m$ count the primes dividing $m$ in $(X^{47/100},X^{52/100}]$. If $m\le X$ has a factor $p\in I$, then any different prime $r>X^{47/100}$ dividing $m$ satisfies $r\le X^{52/100}$. The total marked count with an additional large prime at the first site is therefore at most

$$
 \sum_{n<X} A_n(Z_n-1)A_{n+1}.
$$

This product is nonnegative, including when $A_n=0$. The joint Dickman distribution proof establishes asymptotic independence of every pair of bounded fixed functions of the two vectors of counts in $1/J_0$-spaced exponent bins for fixed $J_0$. Here $J_0=100$ suffices. Counts with prime multiplicity in the source can be replaced by distinct-prime counts, since the density of a repeated prime above $X^{47/100}$ tends to zero and all functions here are bounded. The single-site mean of $A_m$ tends to $\lambda$, while

$$
 \frac1X\sum_{m\le X}A_m(Z_m-1)
 \le \sum_{\substack{p\in I,\ X^{47/100}<r\le X^{52/100}\\p\ne r}}\frac1{pr}
 \le L(I)L((X^{47/100},X^{52/100}]).
$$

Hence the limiting upper cost at either site is $\lambda^2\log(52/47)$. Subtract both costs from the two-pass count $\lambda^2/4$ in (1). In the retained set each start contributes precisely one marked pair, proving (3). The rational bound uses $\log(49/48)>1/49$ and $\log(52/47)<5/47$. [Two-site distribution of size-bin count vectors](https://github.com/openai/math/blob/main/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026/build/sections/distribution.tex)

One can in addition require every prime $p\le X^{1/16}$ to pass at both sites. The unconditional two-site cost is at most $2T(16)<1/131072$, using $T(k)=\sum_{h\ge k}2^{1-h}\log(1+1/h)<2^{2-k}/k$. The remaining lower density bound $7/(188\cdot49^2)-1/131072$ is positive. Thus for these starts the only possible governor failures lie in the interval $(X^{1/16},X^{47/100}]$. Replacing each $X$-based cutoff by the corresponding cutoff in $n$ gives the same lower bound: discard $n<\delta X$, sandwich the other cutoffs by constant multiples and use Mertens' theorem for the vanishing prime harmonic masses of the resulting intervals, then send $\delta$ to zero. [Small-prime first moment and valuation multiplicities](./CutoffDensity.md)

## Extension to all digits on two assigned primes

More generally, choose compact exponent intervals $I_0,J_0\subset(0,1)$ with $\sup I_0+\sup J_0<1$. Suppose $I_0\subset(1/(h+1),1/h)$ and $J_0\subset(1/(g+1),1/g)$. In the incidence count with $\log p/\log X\in I_0,\ \log q/\log X\in J_0,\ p\mid n,\ q\mid n+1$, the full vector

$$
 \big((\{n/p^{j+1}\})_{1\le j<h},\ (\{(n+1)/q^{\ell+1}\})_{1\le\ell<g}\big)
$$

is jointly uniform on its torus in the limit $X\to\infty$. An empty coordinate range means that site has no possible carry at its assigned prime. The normalized zero-mode mass is the product of the two prime harmonic masses as before. This statement averages over prime marks. It allows arbitrary rectangles in the joint digit vector.

To see this, fix a nonzero Fourier mode with coefficients $u_j,v_\ell$ and again exchange sites to arrange $P\le Q,\ p\asymp P,\ q=Qz$, $1\le z\le2$. Absorbing endpoint constants into the boxes, the phase increment of the same CRT progression becomes

$$
 F(z)=A z+\sum_{\ell=1}^{g-1}C_\ell z^{-\ell},\qquad
 A=Q\sum_{j=1}^{h-1}u_j p^{-j},\quad C_\ell=v_\ell p Q^{-\ell}.
$$

Write $D=\max(|A|,\max_\ell |C_\ell|)$ and $T=X/(PQ)$. There is $\delta>0$ depending on the two compact cells with $T\gg X^\delta$ and $TD\gg X^\delta$. For the latter assertion, if $u\ne0$ its lowest nonzero index $j$ dominates the sum defining $A$, giving $T|A|\gg X/p^{j+1}$. If $v_\ell\ne0$, then $T|C_\ell|\gg X/Q^{\ell+1}$. Every exponent used is strictly inside its band. Also $|C_\ell|$ is bounded in terms of the fixed mode because $p\ll Q$.

If $D$ exceeds a sufficiently large constant depending on the mode, then the linear term dominates the derivative, $|F'|\asymp D$ on $[1,2]$. For $\tau=T^{-1/2}$, at most $O(D)$ integers $m$ are within $\tau$ of the range, and each sublevel set $|F-m|\le\tau$ is contained in one interval of length $O(\tau/D)$. Thus the fraction of resonant integer $q$ in its box is $O(\tau+D/Q)$; here $D/Q\ll 1/P$ with a mode-dependent constant. The nonresonant exponential sums save a factor $O(1/(T\tau))$.

If $D$ is bounded, put $\tau=\sqrt{D/T}$; now $T\tau=\sqrt{TD}\to\infty$ and $\tau/D=(TD)^{-1/2}\to0$. Only boundedly many $m$ occur. Put $L=g-1$, or $L=0$ when no inverse powers occur. The polynomial

$$
 R_m(z)=z^L(F(z)-m)
$$

has degree at most $L+1$ and some coefficient of size $D$ in a degree other than $L$, so $m$ cannot cancel it. On $[1,2]$, polynomial interpolation at fixed distinct points shows $\sup|R_m|\gg_L D$. Its set where $|R_m|\le 2^L\tau$ has measure $O_L((\tau/D)^{1/(L+1)})$. Indeed, from a sublevel set of measure $w>0$ choose $L+2$ points successively separated by $\gg_L w$. Lagrange interpolation there gives $\sup|R_m|\ll_L \tau w^{-(L+1)}$. The sublevel set is a union of $O_L(1)$ intervals. Hence the fraction of resonant integer $q$ is $O_L((TD)^{-1/(2(L+1))}+1/Q)$. All these savings are powers for fixed modes and fixed interior cells. The same box summation and Weyl criterion prove the claim.

### A consequence for the covariance of failed-prime counts

For $R\ge2$ integral define $Z_R(m;X)=\#\{p\le X^{1/R}:v_p(C_m)<v_p(m)\}$. The extension implies, unconditionally, that for integers $R,S\ge2$,

$$
 \lim_{X\to\infty}\frac1X\sum_{n<X,\ n\ge1}Z_R(n;X)\,Z_S(n+1;X)
      =T(R)T(S).                                                       \tag{4}
$$

These are unweighted counts. Since the marginal means are $T(R)$ and $T(S)$, their limiting covariance vanishes. This gives a mixed second moment for the whole sub-square-root range at true unit spacing.

First work with $p\mid m,\ p\nmid C_m$, omitting multiplicities. For finitely many fixed bands $R\le h<H,\ S\le g<H$, trim a fixed $\eta$-neighborhood of each exponent boundary. The product of the two half-cube volumes is $2^{1-h}2^{1-g}$. The zero-mode mass is the product of the two harmonic sums. The weights of the omitted boundary strips tend to zero as $\eta\to0$, since the number of divisors from the other finite set of bands is bounded and the prime harmonic masses of the strips vanish. This also removes the corner at exponent sum one when $R=S=2$.

For the infinite tails one needs a second moment. If $Y_H(m)$ counts no-carry hits at odd $p\le X^{1/H}$, the one-prime block argument bounds its mean by $O((2/3)^H)$. For $p\ne q$ in bands $h,j\ge H\ge4$, keep the lowest $\lfloor h/2\rfloor,\lfloor j/2\rfloor$ positions at the respective primes. The combined modulus is $\le X$. The Chinese remainder theorem then bounds the normalized count at these two primes at the same site by

$$
  \frac{2}{pq}(2/3)^{\lfloor h/2\rfloor+\lfloor j/2\rfloor-2}.
$$

The harmonic sums in each band are uniformly bounded, so $\mathbb E[Y_H^2]\ll(2/3)^H$. Translation by one leaves the estimate valid. The full $Z_R$ with the simple no-carry definition have uniformly bounded second moments by splitting at any fixed $H$ and using the bounded number of larger divisors. Cauchy–Schwarz thus removes either tail from the product.

Finally the full valuation count and the simple count differ by $o(1)$ in normalized $L^2$. At each fixed prime both individual failure probabilities tend to zero, by the fixed-demand digit argument. Beyond any fixed $D$, the difference is bounded by $\sum_{p>D}1_{p^2\mid m}$. Its second moment is $O(\sum_{p>D}p^{-2}+(\sum_{p>D}p^{-2})^2)$, by counting multiples up to $X$. This tends to zero with $D$. This proves (4). One may also use the intrinsic cutoffs $m^{1/R},m^{1/S}$: after removing the $L^2$ tails, the finite-band counts are bounded, so discarding $m<\delta X$ and the constant-ratio endpoint strips has vanishing effect as $\delta\to0$.

Neither (1) nor (4) tests the full factorizations jointly. In particular the progression has $T=X/(PQ)$ choices only when the exponents of the two assigned primes sum to less than one. Pairing a very large factor at one site with a nontrivial mark at the other can put $PQ>X$, where even the starting CRT progression has at most one representative. A two-site governor statement also requires higher joint information about the primes on the two sides.
