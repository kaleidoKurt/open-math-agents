# Simultaneous ordinary and half-index divisibility has positive lower density

Let $C(n)=\binom{2n}{n}$. A positive lower proportion of odd $m$ satisfy

$$
 m\mid C(m), \qquad m\mid C((m-1)/2).
$$

In particular the coherent half-index set $H=\{b:2b+1\mid C(b)\}$ has positive lower natural density. It contains arbitrarily long arithmetic progressions by Szemerédi's theorem. Their common difference can be required to be a multiple of any prescribed integer, by taking a longer progression and retaining every specified number of terms. Unit spacing remains an additional condition. This argument gives a positive lower bound without assuming a joint limit law for neighbors or importing an unproved independence statement.

## Three distinct large prime divisors

Use $x<m\le2x$, with a fixed $0<\delta<0.005$. Select distinct primes in the following ranges,

$$
 x^{.27}<q_1\le x^{.28}, \quad x^{.33}<q_2\le x^{.34},\qquad
 x^{1-\delta}<D=q_1q_2q_3\le x^{1-\delta/2}.
$$

The exponent of $q_3$ is in $(.375,.40)$ for these choices. There are $\gg\delta x$ unmarked odd $m=rD$, uniformly in the main coefficient as $\delta\downarrow0$ after the $x$ limit. Indeed each $D$ allows $(1+o(1))x/(2D)$ odd cofactors, since $x/D\ge x^{\delta/2}$. For each $q_1,q_2$ the harmonic mass of $q_3$ is

$$
 \log\!\left(\frac{1-\delta/2-z_1-z_2}{1-\delta-z_1-z_2}\right)+o(1)\gg\delta,\qquad z_i=\log(q_i)/\log x .
$$

The error is uniform in $q_1,q_2$ at fixed $\delta$ by Mertens' theorem. Both other prime intervals have fixed positive harmonic mass. Each $m$ has a unique representation of this type, since $r\le2x^\delta$ is smaller than the three disjoint prime intervals.

## Independent torus coordinates at level two

Within this positive-mass family impose

$$
 \left\{\frac{m}{2q_i^2}\right\}\in(4/5,9/10), \qquad i=1,2,3.
$$

The asymptotic marked mass is $(1/10)^3$ times the unmarked mass, up to $o_\delta(x)$. Here are details sufficient to check the equidistribution. In each dyadic prime box $Q_i<q_i\le2Q_i$, fix the odd cofactor $r$. For a fixed nonzero integer frequency vector choose $h$ with $k_h\ne0$. After fixing the other two primes, all range and product restrictions cut $q_h$ to an interval; the phase is

$$
 f(q_h)=a q_h+\beta/q_h,\qquad
 \beta=k_h r\prod_{i\ne h} q_i/2 .
$$

On a nonempty section $|\beta|/Q_h\gg_k x/Q_h^2\gg x^{.19}$. Also $Q_h\gg x^{.26}$ and $|\beta|=O_k(x)$. In the prime exponential sum estimate of Ford and Konyagin, Lemma 3.3, take $r_1=r_2=1$ and $A=x^{.01}$. Then $A\le Q_h^{1/6}$, $|\beta|\ge Q_h A$ and the coefficient-ratio condition is automatic. Their derivative order is uniformly bounded since $\log x/\log Q_h$ is bounded. The sum over section primes is $O_k(Q_h x^{-\eta})$ for a fixed $\eta>0$, after absorbing log powers. The number of choices of other primes is at most the product of their box lengths. On a nonempty box $\prod_i Q_i\le2x/r$. Thus the Fourier sum per $r$ and box is $O_k(x^{1-\eta}/r)$. Sum over $r\le2x^\delta$ and $O((\log x)^3)$ boxes. All nonzero normalized Fourier coefficients tend to zero. Trigonometric majorants and minorants for the fixed box, with approximation accuracy taken to zero after the $x$ limit, give the stated mass. This uses a real coefficient $\beta$ directly within the primary lemma. [Ford and Konyagin, Lemma 3.3 and the reciprocal-phase argument in Proposition 3](https://ford126.web.illinois.edu/wwwpapers/binomial.pdf)

For all large $x$, a marked triple supplies one carry for each $q_i$ in both additions. For the ordinary site use $\{m/q_i^2\}\in(.6,.8)$. At the half site subtract $1/(2q_i^2)$ from $\{m/(2q_i^2)\}$. Both residues exceed one half, and $q_i\parallel m$. Hence only prime factors of $r$ still need checks.

## A uniform bound for all smaller primes

For either the ordinary or the half site, the upper proportion of odd $m\in(x,2x]$ with a deficiency at any $p\le x^{2\delta}$ is $O(\exp(-c/\delta))$ for an absolute $c>0$. The bound is relative to the ambient interval, so it also bounds the marked inputs lost.

For each fixed odd $p$, truncate $v_p(m)$ at $E$. The upper proportion with $p^E\mid m$ is at most $1/p^E$. For each remaining valuation $1\le e<E$, write $m=p^e u$. At the ordinary site the carry count is $\kappa_p(u)$ and at the half site it is $\kappa_p((u-1)/2)$. As $m$ runs through odd multiples with exact valuation $e$, the low $J$ digits of $u$ or $(u-1)/2$ are uniform on fixed allowed residue classes modulo $p^J$. Only the units restriction matters. Each digit larger than $(p-1)/2$ forces a carry, and the proportion of words with fewer than $e$ such digits tends to zero as $J\to\infty$. Let $E\to\infty$. This proves density zero of the fixed-prime defect. For primes $p>Y$ with $p^2\mid m$, count multiples to obtain upper proportion $O(1/Y)+o(1)$, since $p\le\sqrt{2x}$. There is no prime 2 to test.

It remains to bound simple no-carry hits. On $x^{1/(h+1)}<p\le x^{1/h}$, write $m=pu$. The ordinary word is $u$, and the half-index word is $(u-1)/2$. Each ranges in an interval of length $O(x/p)$, even if we discard its parity or units restriction. No carry requires each of the low $h-1$ digits to be at most $(p-1)/2$. Completing to blocks of length $p^{h-1}$ gives at most

$$
 O\!\left(\frac{x}{p}\left(\frac{p+1}{2p}\right)^{h-1}\right)
 \ \le\ O\!\left(\frac{x}{p}(2/3)^{h-1}\right)
$$

possibilities, since $p^h\le x$. Each band's prime harmonic mass is bounded by an absolute constant: if its lower endpoint is at least 2 then its upper endpoint is at most its square and Mertens' bound applies; otherwise the upper endpoint is bounded. For $p\le x^{2\delta}$ the bands have $h\ge\lfloor1/(2\delta)\rfloor$. Sum the geometric bound and let $Y\to\infty$. This proves the stated error separately for both sites.

All residual prime factors obey $p\le2x^\delta\le x^{2\delta}$ for large $x$. The $O(\exp(-c/\delta))$ loss summed over the two sites is smaller than the constant times $\delta$ contributed by the marked triples for a sufficiently small fixed $\delta$. The lower bound holds on every sufficiently large dyadic interval and hence for lower natural density. The translated half-index $b=(m-1)/2$ inherits positive lower density.
