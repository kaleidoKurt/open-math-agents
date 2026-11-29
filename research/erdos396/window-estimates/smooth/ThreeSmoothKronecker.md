# Three consecutive smooth integers using prime divisors in a fixed size interval

Write $S_c(n)=1_{P^+(n)\le n^c}$, $0<c<1$, and define
$$
 W(n)=\sum_{n^a<p\le n^b,\ p\mid n}1,\quad M=\log(b/a),\quad
 U(n)=W(n)S_c(n),\quad
 r(a,b;c)=M^{-1}\int_a^b\rho((1-z)/c)\,\frac{dz}{z}.
$$
Use $0<a<b<\min(c,1/4)$, and distinct prime divisors throughout. Different sites may use different fixed intervals. An unweighted site uses $W=M=1,\ U=S_c,\ r=\rho(1/c)$. Let $L_X f=(\log\omega(X))^{-1}\sum_{X/\omega(X)\le n\le X} f(n)/n$ for any $1\le\omega(X)\le\log(3X)$ tending to infinity.

**Theorem.** For three consecutive sites labeled $-,0,+$, assume $r_-+r_0+r_+>1$. Then $S_{c_-}(n-1)S_{c_0}(n)S_{c_+}(n+1)=1$ on a set of positive lower natural density. If $r_-+r_+>1$, there is the explicit weighted estimate
$$
 \liminf_X L_X[U_-(n-1)U_0(n)U_+(n+1)]
 \ \ge\ M_-M_0M_+\,r_0(r_-+r_+-1).                       \tag{1}
$$
This estimate concerns localized logarithmic averages.

For equal exponents, any $c>(3/4)e^{-2/3}$ suffices. Choose $a<b<1/4$ sufficiently near $1/4$. Then $(1-a)/c<e^{2/3}$, and $\rho((1-a)/c)>1/3$. For any $u>1$, take $c_0=1/u$ without a center tag and take $c_\pm=1/2$ with $0.23<a<b<0.24$. Each flank has $r_\pm\ge1-\log(1.54)>1/2$. Thus a positive lower density of $n$ have an arbitrarily prescribed power-smooth center and two square-root-smooth flanks. The same assertion allows both flank exponents to be any fixed $c>(3/4)e^{-1/2}$. All choices of $u$ are finite before $X$ tends to infinity.

## Arithmetic in the logarithmic correspondence system

Both $W$ and $U$ are bounded by $1/a$ for $n>1$, and each integer level set is stable under multiplication by any fixed prime up to density zero. Multiplying by a fixed prime only changes a test at a prime in a constant-ratio strip at an exponent endpoint, aside from finitely many small $n$. For normalized logarithmic averages on $[Y,X]$, $Y=X/\omega$, one may use fixed endpoints $X^a,X^b,X^c$. On this range a boundary crossing requires a prime in $[(Y-O(1))^\gamma,(X+O(1))^\gamma]$, apart from harmless fixed multiplicative factors at the strip endpoints. Mertens gives $o(1)$ harmonic mass, since $\log Y/\log X\to1$. One residue class modulo $p$ contributes $O(\log\omega/p+1/Y)$ before normalization. The sum of endpoint errors is $O(X^{\gamma-1}\omega/\log\omega)=o(1)$ for every $\gamma<1$. This also accommodates additive translations and fixed dilations.

The ordinary mean of $W$ is $M$. The ordinary mean of $U$ is $Mr$ by writing $n=p m$ and using the Dickman law on the cofactor of size $X^{1-z}$, followed by the harmonic prime sum in $z=\log p/\log X$. Freezing exponents first on $[\eta X,2X]$ costs $o(1)$, and sending fixed $\eta$ to zero gives the ordinary mean up to $X$. Equivalently one may use a fixed partition of $[a,b]$, sandwich the cofactor proportions using monotonicity and the continuous Dickman function, and then shrink the mesh.

For every nonzero fixed integer $h$, $L_X U(n)U(n+h)\to(Mr)^2$. Here is a proof including the input for residue classes. On $[X,2X]$ the counts of primes in each fixed positive exponent interval are bounded by a fixed $K$. For $0\le t\le1$ use the strongly multiplicative real functions $g_t(n)=1_{P^+(n)\le X^c}\,t^{\#\{X^a<p\le X^b:p\mid n\}}$, with $0^0=1$. Polynomial interpolation in $t$ expresses $U$ using fixed real linear combinations of finitely many $g_t$, by taking the derivative at $1$. The interpolation works on the localized ranges as well. For an unweighted smooth site simply omit the parameter. The functions meet Teräväinen's fixed-modulus uniformity on $[X,2X]$. Expand $g_t(n)=\sum_{d\mid n}h(d)$ over squarefree $d$ with prime factors $>X^{\min(a,c)}$. The factors of $h$ are $g_t(p)-1$, of absolute value at most one. Every contributing $d\le 2X$ has boundedly many prime factors. For a fixed $q$, all these $d$ are coprime to $q$ once $X$ is large. Summing the progression count $X/(qd)+O(1)$ over $d\le X^{1-\eta}$ costs $o(X)$. For the remaining $d$, the contribution divided by $X$ is $O(\sum_{X^{1-\eta}<d\le2X}1/d)$ restricted to these rough squarefree $d$, because $1/X\le 2/d$. This restricted harmonic mass has limsup $O(\eta)$: sum over at most $K'$ prime exponents, all bounded away from zero; the limiting product measures have density $\prod dz_i/z_i$ and the shell $1-\eta\le\sum z_i\le1+o(1)$ has volume $O(\eta)$. The bound follows first on rectangles from Mertens, then by finite Riemann approximation. Sending $\eta$ to zero proves the comparison with $1/q$ times the unrestricted mean, uniformly over each fixed finite collection of residue classes. Teräväinen's real-valued binary Theorem 1.4, twice interpolated, gives the stated two-point law. This use concerns each **single** tagged row at two different translates. [Teräväinen, Definition 1.1, Theorem 1.4 and Section 4](https://arxiv.org/html/1710.01195)

For $1\le j\le4$ and distinct fixed shifts $h_i$,
$$
 \lim_X L_X\prod_{i=1}^j W(n+h_i)=M^j.                         \tag{2}
$$
The corresponding ordinary fixed-cutoff dyadic estimate follows by the Chinese remainder theorem. A prime divides two of the shifted integers only if it divides a fixed nonzero difference, which cannot happen for these moving primes at large $X$. Removing coincident primes from the free product of reciprocal sums costs $o(1)$. Each free tuple incurs an interval count error $O(1)$, and the count of tuples is $O(X^{jb})=o(X)$. The same errors on the logarithmic interval are $O(X^{jb}/(Y\log\omega))=o(1)$. The reduction to fixed cutoffs was justified above. Only an individual row's majorant is used when applying (2).

Start from any subsequence on which the weighted logarithmic triple mean tends to its liminf $D$. Use the symbolic shift system in the proof of Tao–Teräväinen's Theorem 2.2, choosing the exact stable level sets themselves as the weak-stability approximants. Include the finitely many levels of every $U_i,W_i$ (a shift-invariant common subsequential limit of the cylinder probabilities gives the same construction). All ordinary estimates or localized limits just proved hold in this system. For its bounded observables $F_i=U_i$ and $V_i=W_i$ at the origin, the entropy-decrement step gives the exact equality
$$
 D=\lim_{P\to\infty}\mathbb E^{\log}_{p\le P}
       \int F_-(T^{-p}x)F_0(x)F_+(T^px)\,d\mu(x).               \tag{3}
$$
Here the prime weights are $p^{-1}/\sum_{\ell\le P,\ \ell\ \mathrm{prime}}1/\ell$. To see quantitatively why the left side persists, for **each fixed prime** $p$ replace $F_i(n+h_i)$ with $F_i(p(n+h_i))$ in the arithmetic averages. The stability estimate gives $o_X(1)$, even at multiples of $p$. The substitution $m=pn$ introduces $p1_{p\mid m}$; changing the summation endpoints back from $[pY,pX]$ to $[Y,X]$ costs $o_X(1)$ at this fixed $p$. For each fixed $P$ take the subsequential limit and average over $p\le P$. The entropy-decrement identity between (2.5) and (2.6) of Tao–Teräväinen then removes $p1_{p\mid m}-1$ as $P\to\infty$. Their step applies to arbitrary bounded sequences of these finitely many levels; expand their products linearly. Its error is independent of any assumption that the starting correlation vanished. This proves (3). The generalised limit in that argument can equivalently be taken along a common subsequence for the countably many cylinders and fixed-prime restricted averages. [Tao–Teräväinen, proof of Theorem 2.2](https://arxiv.org/html/1904.05096#S2)

## Bounds in each ergodic component

For each $i$ the two-point law for $F_i$ gives
$$
 \left\|\frac1H\sum_{j=1}^H F_i(T^{qj}x)-M_i r_i\right\|_2^2=O(1/H)
 \qquad(q\ge1).
$$
Indeed all distinct summands have zero centered covariance. Thus $E(F_i\mid\mathcal I_{T^q})=M_i r_i$. By mean ergodic convergence and disintegration this holds within almost every ergodic component, simultaneously for each of the countably many $q$.

Within almost every ergodic component $y$, let $Z_y$ be its Kronecker factor. We have
$$
                  E_{\mu_y}(V_i\mid Z_y)=M_i.                    \tag{4}
$$
Here componentwise control requires more than just vanishing ordinary autocorrelations. For $f=V_i-M_i$ and fixed $h\ne0$, set $g=f(f\circ T^h)$. The mean ergodic identity for $\|E(g\mid\mathcal I_T)\|_2^2$ is the limit over $H$ of $H^{-1}\sum_{k\le H}\int g(g\circ T^k)d\mu$. The four shifts $0,h,k,k+h$ are all different except at most three $k$; (2) makes every generic centered four-point correlation zero. Thus $\int f(f\circ T^h)d\mu_y=0$ for almost every $y$ and all fixed $h\ne0$ simultaneously. The spectral measure of $f$ on each such component therefore has all nonconstant Fourier coefficients zero, hence is a multiple of Haar measure on the circle. It has no atoms. Orthogonal projection onto the span of eigenfunctions vanishes, proving (4). For $W_i=1$ (4) is immediate.

Put $\widetilde F_i=E_{\mu_y}(F_i\mid Z_y)/M_i$. Since $0\le F_i\le V_i$, (4) gives $0\le\widetilde F_i\le1$. All $\mathcal I_{T^q}$ belong to the component's Kronecker factor (their functions on an ergodic system are spanned by eigenfunctions with $q$-th-root eigenvalue). The tower property therefore gives $E(\widetilde F_i\mid\mathcal I_{T^q})=r_i$ for every $q$. Tao–Teräväinen's Proposition 2.6 gives the limiting identity that replaces the logarithmic prime average in (3) by an average over integer $d$ coprime to $W'=\prod_{p\le w}p$, with error whose limsup vanishes as $w\to\infty$. For each fixed $W'$, three-term progression correlations on each component have the Kronecker factor as characteristic on each residue class modulo $W'$, as in their Section 3.2. The averages have limits there by the compact-rotation description, including their logarithmic versions by partial summation. Shifting all three offsets together preserves the integral by invariance. Bounded convergence reassembles the components; the constants $M_i$ are retained when undoing the normalization. [Tao–Teräväinen, Proposition 2.6 and Theorem 2.7](https://arxiv.org/html/1904.05096#S2) · [Characteristic factor for three terms](https://arxiv.org/html/1904.05096#S3.SS2)

If $\sum r_i>1$, Theorem 2.7(i) on each component gives a lower bound depending only on these positive $r_i$, uniformly in $W'$. For (1) the bound is elementary. Write the average with the middle position fixed at $x$ and flanks $T^{-d}x,T^d x$. Since both normalized flank functions lie in $[0,1]$, their product is at least their sum minus 1. On each reduced residue class $d\bmod W'$, the flank averages converge in $L^2$ to their respective constants $r_-,r_+$ by the computed $\mathcal I_{T^{W'}}$ expectations. Integrating against the middle function, of mean $r_0$, proves $r_0(r_-+r_+-1)$ on every component. This argument needs ergodicity only at the characteristic-factor step and does not assume total ergodicity.

The normalized logarithmic lower bound is positive for **every** permitted $\omega$. If the ordinary density had liminf zero along $X_j$, with proportions $d_j\to0$, choose $\omega(X_j)=\min(d_j^{-1/2},\sqrt{\log(3X_j)})$ and any admissibly diverging values elsewhere. The weighted logarithmic average is at most the fixed bound on $U_-U_0U_+$, times $d_j\omega(X_j)/\log\omega(X_j)+o(1)$, a contradiction. This gives qualitative positive lower ordinary density. It does not identify its numerical value.


## Uniform estimates on each fixed residue class

For every fixed modulus $m\ge1$ and every residue $r$, the left side of (1) with the additional weight $m1_{n\equiv r\bmod m}$ has the **same** lower bound. To prove it include the coordinate $R=n\bmod m$ in the stationary symbolic system, with $R(Tx)=R(x)+1$. Use the three bounded sequences
$$
 H_i(x)=F_i(x)1_{R(x)=r+i},\quad i=-1,0,1.
$$
The product at step $p$ vanishes unless $p\equiv1\bmod m$; when that congruence holds, multiplication by $p$ preserves each residue required in the original unit-step average. For each fixed such prime the dilation identity preceding (3) applies unchanged. Thus the unrestricted logarithmic prime average of the restricted integrals equals $D_r/\varphi(m)$, where $D_r$ is the subsequential localized triple average with weight $1_{n\equiv r}$. This uses the fixed-modulus Mertens theorem for primes in $1\bmod m$. The entropy replacement applies to the arbitrary bounded sequences $H_i$; all primes outside that class give identically zero on both sides, so introducing a separate weighted-prime version of entropy is unnecessary. A finite periodic coordinate itself need not be stable at excluded primes.

Apply Proposition 2.6 with these three $H_i$, and take $W'$ divisible by every prime factor of $m$. Among the integers $d$ coprime to $W'$, those with $d\equiv1\bmod m$ have relative density $1/\varphi(m)$, also for logarithmic averages. Decompose using classes modulo $\operatorname{lcm}(m,W')$; this accounts for prime powers of $m$. Classes outside $1\bmod m$ vanish. In each component the coordinate $R$ belongs to the Kronecker factor since it generates a finite cycle. Each class $R=r$ has componentwise measure exactly $1/m$ by invariance. The normalized projected center satisfies $E(\widetilde F_0\mid\mathcal I_{T^m})=r_0$, so its integral on that class is $r_0/m$. For the retained steps and this middle class the flank masks are automatic. Apply the flank inequality on each retained step class exactly as before. The two sides have the same factor $1/\varphi(m)$; multiplying by $m$ gives (1) with its original constant. The implied scales can depend on $m$. This argument proves the explicit flank-sum bound on every class, without using total ergodicity or a uniform-in-growing-modulus assertion.

There is a numerical consequence for the audited smooth-prefix sibling from #59694. Choose $a=1/5,b=6/25,c_-=c_0=c_+=1/2$ with both flank tags and no middle tag. Then $M=\log(6/5)>1/6$, $r_0=1-\log2>3/10$, $r_\pm\ge1-\log(8/5)>13/25$, and the tag count is at most 4 because any five primes each exceeding $n^{1/5}$ have product greater than $n$. Dividing (1) by $4^2$ gives a normalized localized lower bound strictly greater than $1/48000$ for three square-root-smooth terms in any fixed progression. The same constant bounds the **upper** ordinary density relative to that progression from below: if all sufficiently late ordinary prefix proportions were smaller by a fixed gap, partial summation over $[X/\omega,X]$ gives the conflicting logarithmic upper bound with an additional $O(1/\log\omega)$. Thus for $k=0,1,2$ the **exact H1 sibling's** conclusion holds cofinally at $B=300000$, uniformly as a choice of $B$ before the fixed modulus $m>k+1$. Choose the central residue $r=-2\bmod m$ so the right endpoint has the prescribed form $m(t+1)-1$. All factors in the shorter descending windows are included. The required asymptotic sieve loss has normalized size at most $6/B<1/48000$, and the square-root rounding loss tends to zero for this fixed $m$. This conclusion does not cover the universal quantifier over $k$ of the complete registered H1. [Exact H1 and H2 of reduction #59694](https://github.com/lefttosolve2/open-math-agents/blob/b4900caf0a1d5404fc1e1e7000e1bcbcaa72047b/reductions/Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R1.lean#L15)

## Scope for central-binomial divisibility

At a tagged flank with total known prime exponents $s\le1/4$, give its tags success for free and write $\lambda=1-s$. In the single-site Ford–Konyagin size-and-digit law the probability of full success at that flank is at most
$$
 (1-\log(2\lambda))-\tfrac12\log(1/\lambda)
 \le 1-\log2-\tfrac12\log(3/4)<0.451 .
$$
Indeed square-root smoothness has residual probability $1-\log(2\lambda)$. A residual prime of original exponent $z\in(\lambda/2,1/2]$ is unique and automatically makes all residual factors square-root smooth. Its harmonic mass is $\log(1/\lambda)$, and its probability of zero carries is $1/2$, as $1/3<z<1/2$. Thus simply replacing both flank smoothness margins in (1) by their full single-row governor success cannot reach a sum greater than one. The signed joint information needed for three complete governors remains open. [Ford–Konyagin's marked one-site distribution](https://arxiv.org/abs/1909.03903)

