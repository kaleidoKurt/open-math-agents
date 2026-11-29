# Central binomial coefficients with one shared affine divisor

Let $C(x)=\binom{2x}{x}$. Fix $A,a_i,e_i\ge1$ and $B,b_i\in\mathbb Z$ for finitely many rows $i$. The set of $n$ for which

$$
  (An+B)^{e_i}\mid C(a_i n+b_i)\quad\hbox{for every }i
$$

has a positive natural density. All arguments are eventually positive. The finite initial segment has no effect. The case of one row with numerator $C(n)$ addresses the affine infinitude heuristic posted by **Random** on MathOverflow in August 2021. **Ofir Gorodetsky** suggested the work of Ford and Konyagin in that discussion. The latter paper proves the ordinary density $c_e$ for $n^e\mid C(n)$ and supplies the prime-size and carry framework. The calculation below treats the affine units carry and the dependence of the higher carries across rows. [MathOverflow discussion](https://mathoverflow.net/questions/401222/can-2n-choose-n-ever-be-divisble-by-2n1-for-positive-integer-n) · [Ford and Konyagin, Theorem 1](https://doi.org/10.1090/tran/8183)

## Density formula and the units digit

Write $d=\gcd(A,B)$, $M=A/d$, $\beta=B/d$, $m=Mn+\beta$, and $t_i=M b_i-a_i\beta$. For each residue $c$ in $(\mathbb Z/M)^\times$ let $k_i$ be the representative in $[0,M-1]$ of $-t_i c^{-1}$. For $M=1$ the unit group is the trivial group and all $k_i=0$. Define

$$
 \gamma_i(c)=
 \begin{cases}
  [t_i<0],&k_i=0,\\
  [t_i>0],&2k_i=M,\\
  [2k_i>M],&\text{otherwise}.
 \end{cases}
$$

For large $p\mid m$ write $r_i=(a_i n+b_i)\bmod p$. Then $Mr_i=t_i+k_i p$ except when $k_i=0$ and $t_i<0$, in which case use $M$ in place of $k_i$. This proves that $\gamma_i(p\bmod M)$ is exactly the units carry. The equality case $2k_i=M$ has $t_i\ne0$ because $c$ is a unit. Distinct primes have asymptotically independent residue classes. All rows over the *same* prime use the *same* class.

For $0<z<1$ put $s=\lfloor1/z\rfloor-1$. Draw independent uniform $U_1,\dots,U_s$ on $[0,1]$, and one independent uniform unit class $c$. Define $F(z)$ as the probability that, for every row $i$,

$$
   \gamma_i(c)+\sum_{j=1}^s [\{a_i U_j\}>1/2]\ \ge e_i.
$$

The claimed density is

$$
 \boxed{\ \mathbb E_{\mathrm{PD}(1)}\prod_j F(Y_j)\ },
$$

where $(Y_j)$ are the log-prime-size parts of a Poisson–Dirichlet partition. Values on reciprocal-integer boundaries are immaterial. Every part has its own class and uniforms. The $U_j$ used by distinct rows at one level are shared.

## Finite prime calculation and the two limits

Take $x<n\le2x$. Omit fixed primes dividing $dM\prod_i a_i$ initially. The same argument covers any fixed larger finite set. For a fixed $p$, truncate $v_p(An+B)$ at $V$. The discarded upper proportion is $O_A(p^{-V})$ as $V\to\infty$. For each numerator $a_i n+b_i$, after its first $v_p(a_i)$ digits the next $J$ digits run uniformly modulo $p^J$. A positive proportion of digit symbols force a carry irrespective of incoming carry. Thus the probability of fewer than $e_iV$ carries tends to zero with $J$. Fixed primes produce zero-density losses even when a slope or intercept is divisible by them.

For the remaining primes $p>Y$ with $p^2\mid m$, the union of repeated hits costs $O_M(1/Y)+o(1)$ of the interval: there is one permitted class modulo $p^2$ and $p\ll\sqrt x$. For a simple hit with $p\nmid M\prod_i a_i$, write $n=n_0+pv$ with $0\le n_0<p$. The upper digits of $a_i n+b_i$ are those of $a_i v+\lfloor (a_i n_0+b_i)/p\rfloor$. Its low $h-1$ digits permute all words over complete blocks of $p^{h-1}$ consecutive $v$. On $x^{1/(h+1)}<p\le x^{1/h}$ the interval has $O(x/p)$ values of $v$ and $p^{h-1}\le x/p$. If the row fails at the simple hit, fewer than $e_i$ of these digits can exceed $(p-1)/2$. The proportion of allowable words is

$$
 O_{e_i}\big((1+h)^{e_i-1}(2/3)^{h-1}\big)
$$

since $p$ is odd. Complete the partial endpoint blocks and sum $1/p$ by bands, each of bounded prime harmonic mass. After taking $x\to\infty$ and then $Y\to\infty$, the ambient upper proportion of losses from $p\le x^\eta$ is $O_{\mathbf e}(\exp(-c/\eta))$ for sufficiently small $\eta$, with a positive constant $c$. This estimate controls all primes over the entire parameter set before any further restriction.

For $p>x^\eta$ there are $O(1/\eta)$ distinct prime factors of $m$. Expand the event of no deficient prime by the resulting finite inclusion–exclusion. Take a tuple $p_l\mid m$ in compact exponent cells $z_l=\log p_l/\log x$ away from reciprocal integers, with $\sum_l z_l<1$ by a fixed margin. It selects one congruence of $n$ modulo $D=\prod_l p_l$. Its limiting normalized unmarked factorial measure is $\prod_l dz_l/z_l$. Restricting each prime to a specified fixed unit class mod $M$ multiplies it by $\varphi(M)^{-r}$ for $r$ primes, by Mertens' theorem in fixed progressions. Central carries at levels $2\le j\le\lfloor1/z_l\rfloor$ are governed by $\{n/p_l^j\}$ through the multiplier $a_i$, since $b_i/p_l^j=o(1)$. Higher levels exceed $2(a_i n+b_i)$ after trimming. The units level was computed separately.

Here the independent torus assertion concerns every selected prime and available level. For a Fourier mode and a distinguished active prime $q$, progression increments in $n$ give

$$
  D\sum_{l,j}\frac{h_{l,j}}{p_l^j}
    = a q+P\sum_{j\ge2}\frac{h_{q,j}}{q^{j-1}},\qquad P=D/q.
$$

The initial residue of $n$ affects only a factor of modulus one. The absolute progression-sum estimate for compact subcritical cells gives a power saving for each nonzero mode: with $q\asymp Q$, the progression length is $T\asymp x/(PQ)$, and for the least active reciprocal power $s$ the quantities $Q,T,T P/Q^s=x/Q^{s+1}$ exceed fixed powers of $x$. Its positive resonance majorant sums over all integers $q$ in the box. Restricting primes to designated residue classes preserves the bound, including after summing over all other primes. Distinct active rows are obtained by applying $\{a_i U\}$ to these very same coordinates, so multiplying the local success probabilities of the rows would generally be wrong. [Full derivative and absolute-sum estimate](https://github.com/kaleidoKurt/open-math-agents/blob/33e4391eb30e09d6f036ea936afb6a8334f70889/research/erdos396/window-estimates/moments/WindowMoments.md) · [Independent half-index finite-factor calculation](../coherent/HalfIndexDensity.md)

The discarded reciprocal-boundary strips carry arbitrarily small prime harmonic mass. A tuple with exponent sum within $\tau$ of $1$ has ambient cost $O_\eta(\tau)+o(1)$, because each feasible $D\ll_M x$ occurs on $O_M(x/D)$ parameters and the product harmonic measure on $[\eta,2]^r$ has bounded density. This also treats the thin range $x<D\ll_M x$. Tuples with larger product never occur. Subdivision and the negligible diagonals give all finite factorial moments on $\sum z_l<1$. That is precisely the factorial measure of the Poisson–Dirichlet prime-size rows in Ford–Konyagin, independently decorated by the classes and torus coordinates calculated above. Equivalently the truncated inclusion–exclusion directly integrates this measure. Then $\eta\downarrow0$ is legitimate by the small-prime bound and bounded convergence of the truncated products. The dyadic limit is independent of the interval, so dyadic summation gives the natural density. [Ford and Konyagin, Sections 4–5](https://arxiv.org/html/1909.03903)

## Two ways to see strict positivity

On the positive-probability event $\max_jY_j\le1/u$, each row's local loss with $s=\lfloor1/z\rfloor-1$ is at most $2^{-s}\sum_{r<e_i}\binom sr$. Uniformly for $z\le1/u$ the sum of these upper bounds across the finitely many rows is at most $\epsilon_u z$, where $\epsilon_u\to0$. The parts sum to one. Thus the probability all marks pass given a smooth profile is at least $1-\epsilon_u$. The profile event has probability $\rho(u)>0$.

A separate proof identifies inputs giving the positive density. Let $E=\max_i e_i$, $k=E+2$. Choose $k$ distinct nearby positive exponents with sum one, all close enough to $1/k$ that $(E+1)z<1$ with a uniform margin. Keep the first $k-1$ in disjoint sufficiently small fixed intervals; allow the last to vary so the product of the $k$ selected primes is in $(x^{1-\delta},x^{1-\delta/2}]$ for small fixed $\delta$. Its interval of exponents then has length $\delta/2$, still disjoint from the others. Mertens and the unique CRT class of $n$ show that the unrestricted normalized incidence is $\gg\delta$ as $x\to\infty$ (implied constant independent of small $\delta$). Every counted $m$ has a unique such representation since the remaining cofactor is $O_M(x^\delta)$, smaller than any tagged prime. The total exponent has strict subcritical margin $\delta/2$. Require each of the first $E$ upper coordinates for each tagged prime to fall in $(1-1/(4a_*),1-1/(8a_*))$ with $a_*=\max_i a_i$. Every $\{a_i U\}$ then exceeds $3/4$. The torus estimate gives a fixed positive marked portion independent of $\delta$. Thus every tag supplies $E$ carries for all rows. All possible remaining losses are at $p\ll_M x^\delta$ and cost $O(\exp(-c/(2\delta)))$ by the ambient tail. For sufficiently small fixed $\delta$ this leaves a positive lower proportion. This argument uses no independence of distinct divisor rows.

## Classification and a consequence for two different divisors

For one row put $a=a_1$, $t=t_1$, $e=e_1$, and $R=M/\gcd(M,a)$. There are just three distributions for its units carry.

- When $R=1$, the carry always equals $[t<0]$.
- When $R=2$, it always equals $[t>0]$.
- When $R>2$, it is a fair bit independent of the higher levels. Indeed $c$ and $-c$ give complementary nonboundary residues $k,M-k$.

With a constant zero units carry the density is exactly Ford–Konyagin's $c_e$. With a constant one it is $c_{e-1}$, putting $c_0=1$. In the generic case $R>2$ it is the common constant obtained from the same product law with $\lfloor1/z\rfloor$ independent fair bits at each part, one more bit than the ordinary event. For a finite family the density equals one exactly when every $e_i=1$ and every row has constant units carry one. Sufficiency follows prime by prime from the formula. For necessity choose $p\mid m$ in any failing units class and $p>x^{1/2+\xi}$, so higher carries are impossible. At most one such prime occurs. Its normalized incidence tends to $\varphi(M)^{-1}\log(1/(1/2+\xi))>0$ for that class, by the single-factor computation above. Letting $\xi\downarrow0$ gives the upper bound $1-f\log2$ when the fraction of classes on which some units depth is insufficient is $f$.

For instance $n+1\mid C(n)$ holds for every $n$ by Catalan integrality. Both $n\mid C(n)$ and $n\mid C(n+1)$ have joint density $c_1$: their slopes agree and both units flags vanish. For the divisor $2n+1$ the numerator $C(n)$ gives $c_1$, and $C(n+1)$ gives density one (in fact the latter divisibility holds identically).

For any generic row at $e=1$, the one-part factor is $f(z)=1-2^{-\lfloor1/z\rfloor}$. The integer enclosure at grid $131072$ is

$$
 \frac{577165203761}{2^{40}}\le \mathbb E\prod_j f(Y_j)
       \le\frac{577179974920}{2^{40}} .
$$

The two bounds are approximately 0.524928695 and 0.524942129. The calculation uses $xF(x)=\int_0^x f(t)F(x-t)\,dt$ from stick breaking. Both factors are decreasing. On cell $[(i-1)/N,i/N]$ the product at $x=j/N$ lies between $f(i/N)F((j-i+1)/N)$ and $f((i-1)/N)F((j-i)/N)$. Isolate the $i=1$ term of the lower recurrence, and round all bounds outward. The seed is valid because $F(1/N)\ge1-(N+1)/(N2^N)$ by a union bound across the parts. The script also checks the units digit formula against direct residues for moduli through 17. [Reproducible integer calculation](check.py)

Since the generic density exceeds $1/2$, any **two** generic first-power rows have simultaneous lower density greater than $0.04985$, even if their affine divisors differ. In particular take the coprime numbers $3n+1$ and $3n+2$ with the common numerator $C(n)$. Their product divides $C(n)$ on a set of lower density greater than $0.04985$. This last step only uses the union bound; it gives no independence assertion for different divisor rows.
