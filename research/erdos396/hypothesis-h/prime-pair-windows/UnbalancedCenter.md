# The whole middle site on the shifted-semiprime family

Let $C(n)=\binom{2n}{n}$. For every sufficiently large fixed $t$, put $G=165^t$, $\theta=1/(G+1)$. There are positive-length fixed intervals $I,J$ such that, for all sufficiently large $x$, at least $c_G x/(\log x)^2$ distinct integers
$$
 z=1+2pq,\quad p\in x^\theta I,\quad q\in x^{1-\theta}J,\qquad X=z^G
$$
with both parameters prime satisfy
$$
                 X\mid C(X+1),\qquad X^2\mid C(X-2).
$$
On the same integers, at both $p,q$ the full width-three product $(X-1)X(X+1)$ passes the single test at $X+1$ and the square test at $X-2$. At all primes $\ell\le x^{31/100}$ this full product passes those same tests. The primes of $X\pm1$ above this cutoff still have to be addressed, apart from those covered by the known deterministic marks. The result does not certify a complete width-three window. No lower cutoff for $t$ is asserted numerically. All limits below hold with $G$ fixed before $x\to\infty$.

## Choosing the two parameter intervals

Put $A=2^{G-1}$, $y=1+7/(8A)$, and choose $I,J$ to be sufficiently narrow intervals about $1,y^{1/G}$. On their rectangle both fractional parts of $A(q/p^G)^G$ and $A(p^G/q)$ are in $(3/4,1)$, with fixed positive distance to its endpoints. At the centers they are $7/8$ and $1-A(1-y^{-1/G})$ respectively, and $0<A(1-y^{-1/G})\le7/(8G)$. Consequently doubling either expression gives fractional part in $(1/2,1)$, away from its endpoints. Expanding $(1+2pq)^G$ shows that its ratios to $p^{G(G+1)}$ and $q^{G+1}$ differ from these doubled expressions by $O_G(1/x)$. Replacing $X$ by $X+1$ or $X-2$ has the same vanishing error. Each parameter therefore supplies a high carry at both inputs. They divide $X-1$ exactly once by the binomial expansion and $p,q>2G$, and both have a separate level-one carry at $X-2$. This choice works for the two half-inputs in SemiprimePair.md as well, using the undoubled expressions. The intervals can always be chosen inside $[.9,1.1]$, so $1.6x<z<2.5x$, with absolute bounds. Let $S$ denote the number of rectangle pairs. The prime number theorem gives $S\asymp_G x/(\log x)^2$. Unique factorization makes all the $z$ distinct.

## A positive proportion with a smooth middle base

We prove with an absolute constant $c_*>0$, independent of $G$ and of the fixed rectangle widths, that
$$
              \liminf_{x\to\infty} S^{-1}\#\{z:P^+(z)\le x^{.31}\}\ge c_* .                 \tag{1}
$$
We use the exponent $.51$ of distribution available from Fouvry and Radziwiłł, Corollary 1.1(i). The long coefficient is the indicator of integers $2q$ in the interval and the short coefficient is the prime indicator on the $p$-interval. The latter satisfies their Siegel–Walfisz condition, also on a fixed proportional subinterval by partial summation or differencing endpoints. The product lies in a fixed dyadic shell after narrowing the rectangle. The residue is the fixed integer $-1$. The exponent inequality is $\theta<17/36-(11/12)(.51)=17/3600$, with a strict margin. Thus, writing $A_d=\#\{z:d\mid z\}$, $g(d)=\mathbf 1_{2\nmid d}/\varphi(d)$, and $r_d=A_d-Sg(d)$, for all fixed $A_0,k$ we have
$$
        \sum_{d\le x^{.51}}\tau(d)^k |r_d|\ll_{G,k,A_0}x(\log x)^{-A_0}.                 \tag{2}
$$
The main term in the paper omits pairs sharing a factor with $d$. For odd $d$, its aggregate correction is $O_G(Sx^{-\theta}\log^{O(1)}x)$: only $p$ can divide $d$, and $\sum_{d\le x^{.51},p\mid d}1/\varphi(d)\ll \log x/(p-1)$. For even $d$ both actual and predicted counts vanish. For the divisor weights first apply the unweighted theorem with arbitrary log savings on dyadic modulus ranges. Then use Cauchy–Schwarz, $|r_d|\ll x\tau(d)/d$ by distinctness of $z$, and the usual divisor moments. These arguments require no uniformity in the rectangle widths as $G$ varies. [Fouvry–Radziwiłł, Corollary 1.1](https://arxiv.org/pdf/1811.08672#page=3)

Put $a=.499, b=.501, c=.31, y=x^\eta$, with $\eta>0$ small and fixed. Write $V(y)=\prod_{r\le y}(1-1/r)$ over primes and $T=V(y)(b-a)\log x$. Count with multiplicity divisors $l\mid z$ in $I_x=[x^a,x^b]$ having $P^-(l)>y$, so the complementary factor $h=z/l$ lies in $I_x^*=[1.6x^a,2.5x^b]$. These endpoints follow from $a+b=1$. Each $z$ contributes at most $2^{2/\eta}$ divisors for large $x$ since its prime factors above $y$ have total multiplicity at most $2/\eta$. All errors denoted $o_\eta(1)$ in the following are taken by first fixing $\eta$, letting $x\to\infty$, and then letting $\eta\downarrow0$.

The total divisor count is $ST(1+o_\eta(1))$. Indeed (2) reduces it to $S\sum_{l\in I_x,P^-(l)>y}1/\varphi(l)$. For rough $l\asymp x^{O(1)}$ this weight is $(1+o_x(1))/l$. The harmonic sum of rough integers on a fixed exponent interval $[x^u,x^v]$ equals $(1+o_\eta(1))V(y)(v-u)\log x$ for $u$ bounded away from zero. This follows from the fundamental lemma for ordinary integers on dyadic intervals with sieve level, for example, the square root of their length, and partial summation. It applies uniformly with the same relative precision to dyads above $x^\xi$ for each fixed $\xi>0$. Endpoint partial dyads cost $O(V(y))$ when applying harmonic upper bounds by full dyads or using dyadic partial summation; the factor tends to 1 for the main sum by taking arbitrarily short fixed proportional subdivisions.

The divisor count lost to $P^+(l)>x^c$ is at most $ST(\log(b/c)+o_\eta(1))$. Sum over the large prime $r\mid l$, write $l=rk$, and first take $k\ge x^\xi$. The preceding upper rough harmonic estimate over $k\in I_x/r$ gives at most $(1+o_\eta(1))V(y)((b-a)\log x+O(1))$ uniformly in $r$. The sum of $1/r$ on $[x^c,x^b]$ tends to $\log(b/c)$. For $k<x^\xi$ the sum of $1/k$ over rough $k$ is bounded by $\prod_{y<r\le x^\xi}(1-1/r)^{-1}=(1+o_x(1))\xi/\eta$, and the harmonic prime sum on $I_x/k$ is at most $(b-a)/(a-\xi)+o_x(1)$ uniformly. Dividing by $T\sim e^{-\gamma}(b-a)/\eta$ makes this last part $O(\xi)$. Take $\eta\downarrow0$ and then $\xi\downarrow0$. This also covers the rough cofactor $k=1$.

To bound the loss to $P^+(h)>x^c$, sum over odd $h\in I_x^*$ with this property, drop the endpoint restriction on $l=z/h$, and upper-sieve $l$ to have no prime $\le y$. In the sequence $h\mid z$, sieving by squarefree $e\mid z/h$ uses $he\mid z$, with multiplicative density $g_h(e)=g(he)/g(h)$. Thus $g_h(2)=0$, and for odd prime $r$ it is $1/r$ if $r\mid h$ and $1/(r-1)$ otherwise. These are dimension-one sieve densities uniformly in $h$: their Euler products above a lower cutoff differ from the ordinary prime products by $1+O(1/\text{cutoff})$, up to the irrelevant prime 2. The upper fundamental lemma with level $x^{.006}$ and cut $x^\eta$ has relative error $o_\eta(1)$, uniformly. Each $he\ll x^{.507}$; grouping its errors costs at most $\tau(he)$, so (2) applies. Therefore the excluded count is at most
$$
 (1+o_\eta(1)) S \sum_{h\in I_x^*,\ P^+(h)>x^c}g(h)V_h(y)+o_x(S),\qquad V_h(y)=\prod_{r\le y}(1-g_h(r)).
$$
The local constant in this switched sum is exact. Let $C_2=\prod_{r>2}(1-1/(r-1)^2)$. Uniformly in odd $h$,
$$
 g(h)V_h(y)=(1+o_x(1))\,2C_2 V(y) F(h)/h,\qquad F(h)=\prod_{r\mid h}\frac{r-1}{r-2}.
$$
For $R\ge1$, $\sum_{h\le R,\ h\text{ odd}} F(h)/h=(2C_2)^{-1}\log R+O(1)$. To see this expand $F(h)$ over its squarefree divisors with weight $\prod_{r\mid d}(r-2)^{-1}$. Both the weighted $1/d$ sum and its log moment converge; the resulting coefficient is $\frac12\prod_{r>2}(1+1/[r(r-2)])=1/(2C_2)$. For each large prime $r\mid h$, $F(rk)\le (1+O(x^{-c}))F(k)$ and the harmonic interval for $k$ has ratio at most $(2.5/1.6)x^{b-a}$, even when its lower bound is cut off at one. The $h$-sum is thus at most $T(\log(b/c)+o_x(1))$, using Mertens for $x^c<r\le2.5x^b$. The two losses leave the factor
$$
                          1-2\log(.501/.31)>0.039.
$$
Choose one sufficiently small $\eta$, once and for all. Bounded multiplicity proves (1), since $T\to e^{-\gamma}(b-a)/\eta>0$. This is the divisor-switching principle behind Friedlander's smooth-shifted-prime bound, implemented for the actual unbalanced convolution. [Lenstra–Pomerance, discussion and proof of Theorem 5](https://pure.mpg.de/rest/items/item_3185527/component/file_3451085/content)

## Kummer failures up to the smoothness cutoff

For every prime $r$, a carry at level $k$ means $\{n/r^k\}\ge1/2$. Write $W=(X-1)X(X+1)$. On this section's good set we prove the full exponents $v_r(W)$ at $X+1$ and $2v_r(W)$ at $X-2$ for all $r\le x^{.31}$. Replacing the full triad by the center alone in the proof is legitimate as well.

For fixed $B$, the proportion failing at any $r\le B$ tends to zero with $x$, without restricting either prime to a fixed class. Equidistribution of primes in fixed reduced progressions makes $pq$ Haar uniform on local units in the limit for all fixed residue tests. The measure induced on $z=1+2pq$ is absolutely continuous. Except at finitely many roots of $W$ and of the derivative of $z^G$, $v_r(W)$ is locally constant and either input $z^G+h$ sends a sufficiently small residue ball to the uniform measure on an image ball. For this last statement choose a radius exponent greater than the derivative valuation, divide the Taylor expansion by the power of $r$ in its linear term, and lift uniquely modulo successive powers. Almost every integer in an image ball has infinitely many base-$r$ digits $\ge\lceil r/2\rceil$. Thus a finite union of residue cylinders can certify both inequalities outside any prescribed measure, which proves the assertion.

Choose $B>2G$. For $B<r\le x^{.31}$, $r\ne p$, the polynomial $z$ and the two signed polynomials $z^G\pm1$ have at most $2G+1$ roots altogether modulo $r$ in the variable $q$, all simple and disjoint. Treat only $r^2\mid z$ as repeated at the center, whose valuation in $X$ is then $>G$. Brun–Titchmarsh in $q$ modulo $r^2$ bounds the relative cost of any repetition in the three polynomials by $O(G\sum_{r>B}r^{-2})$. The interval for $q$ has length a fixed constant times $Q=x^{1-\theta}$, and $r^2\le x^{.62}$, so the limiting relative constant is absolute, independently of $G$ and the rectangle widths. Nonunit classes contain no primes for these large $q$. The exception $r=p$ is already settled, and $r=q$ exceeds the cutoff.

For a simple central root, put $u=z/r$. A high mark from $\{u^G/r^j\}$ is at level $G+j$. We need $G$ high marks. The first $G$ levels give further marks at $X-2$, since $-2\bmod r^j$ is in the upper half. For simple signed roots we need only one high mark; the first level at $X-2$ is $-1$ or $-3\bmod r$. In either case a mark with a fixed positive phase margin survives going to either endpoint.

Put $a_0=1/(100G)$. For $B<r\le x^{a_0}$, use $k=\lfloor\log_r x^{1/3}\rfloor\ge 100G/3-1$. At a simple central root $u\bmod r$ is nonzero. Conditional on this residue, the higher digits of $u^G$ through its reduction mod $r^{k-1}$ are uniform independently, since the derivative $Gu^{G-1}$ is a unit. At signed roots the same holds for the higher digits of $(X\pm1)/r$, by the simple derivative even without fixing the first digit. In either case each of $k-2$ independent positions has probability at least .4 to carry by its digit alone. The digit cutoff $(r+1)/2$ leaves a margin at least $r/2$ in the site value above the midpoint and $r$ below the next multiple, giving the same mark at both bounded shifts. With $k\ge 30G$, the binomial/Hoeffding bound for fewer than $G$ successes is $O(e^{-c_1 k})$ for an absolute $c_1>0$. Relative counting conditional on $q$ prime costs at most a fixed constant by Brun–Titchmarsh on each unit class mod $r^k\le x^{1/3}$; each initial root costs $O(1/r)$. Dyadically grouping $k\in[K,2K)$, the reciprocal-prime sum is bounded absolutely by Mertens on $(v,v^2]$ with harmless endpoint constants. Therefore the total loss here is $O(G e^{-c_2G})$ for an absolute $c_2>0$.

For $x^{a_0}<r\le x^{.31}$ fix $p$ and one of the root classes $q\bmod r$. Put $H=54G/25$ (integral for $t\ge2$). Use all phases $X/r^{G+j}$, $1\le j\le H$, on the fixed class. A point of the torus with at least $G$ coordinates in $U=(.501,.999)$ supplies $G$ high marks at both inputs. Under product Lebesgue measure the complementary closed set has volume at most
$$
 \exp\{-2(H|U|-G)^2/H\}\le e^{-G/200}.
$$
For each fixed $G$ it has a nonnegative trigonometric-polynomial majorant $P$ of mean at most $2e^{-G/200}$, by outer regularity, continuous majorization and uniform trigonometric approximation. The polynomial and its frequencies may depend arbitrarily on $G$.

Set $R=x^{1/(10000G^3)}$. On imposing also $d\mid q$, $d\le R^2$, the variable $q=q_0+rdn$ runs over an interval of length $N\asymp_G Q/(rd)$. As $R^2<r$ this defines one residue. The term in the phase of a nonzero Fourier vector has leading $n^G$ coefficient
$$
 (2pd)^G \sum_{j=1}^H h_j/r^j.
$$
If $j_*$ is its last nonzero index, the reduced denominator is exactly $r^{j_*}$, because $r\ne p$ and $r$ eventually exceeds every fixed Fourier frequency. This identity works also at a signed root; the value of $z\bmod r$ affects only the lower coefficients. Bourgain's Theorem 5 with exponent $1/(G(G-1))$, after translating the integer interval, bounds each nonconstant Fourier sum by $O_G(Nx^{-1/(250G^3)})$. In fact the Weyl bracket is $r^{-j_*}+N^{-1}+r^{j_*}N^{-G}\ll_G x^{-1/(100G)}$, because $.31H/G=.6696$ and $1-\theta-.31-2/(10000G^3)>.689$. The $N^\epsilon$ factor can be absorbed. [Bourgain, Theorem 5](https://arxiv.org/pdf/1601.08173#page=5)

Use the classical Selberg prime majorant $(\sum_{d\mid q,d\le R}\lambda_d)^2$, $|\lambda_d|\le1$, $\lambda_1=1$, with the usual minimizing weights for local density $1/d$. The main quadratic sum $\sum_{i,j}\lambda_i\lambda_j/[i,j]$ is $(\sum_{m\le R}\mu^2(m)/\varphi(m))^{-1}\sim1/\log R$. Multiplying by $P$, the error when summing Fourier estimates over the pairs of weights is $O_G(R^2+ (Q/r)R^2 x^{-1/(250G^3)})$. Summed over $r\le x^{.31}$, this is $o_G(Q/\log Q)$. Dividing the main term by the prime count of the original $q$-interval cancels its fixed width. For each of the at most $2G+1$ roots the relative bound is at most $(1+o_G(1))20000G^3 e^{-G/200}/r$. Summing $1/r$ over $[x^{a_0},x^{.31}]$ costs $O(1+\log G)$. This argument sums over all integers after upper sieving and does not assume a Weyl estimate on the primes. [Selberg's upper sieve, Theorem 13.1](https://kskedlaya.org/ant/chap-selberg.html)

Combining the bounds gives, after letting $B\to\infty$ for each fixed $G$, an upper limiting relative failure of
$$
     O\bigl(G e^{-c_2G}+G^4(1+\log G)e^{-G/200}\bigr).
$$
The implied constants in this limiting estimate are absolute. Fix $G=165^t$ large enough that this is below $c_*/2$, with $c_*$ from (1). The remaining smooth bases have every central prime covered at the required exponent. The same counting also pays the stated parts of the neighboring sites.

The September 2026 Poisson–Dirichlet theorem for prime predecessors is not needed. Its Theorem 1.1 samples a prime minus one and Theorem 3.1 uses a divisor-marked $mn-1$ with a rough companion and an invariant test function. Neither directly supplies an estimate for the digit tests at $2pq+1$. [Prime-predecessor preprint](https://github.com/openai/math/tree/main/preprints/The-Poisson-Dirichlet-Law-for-Prime-Predecessors-September-24-2026)
