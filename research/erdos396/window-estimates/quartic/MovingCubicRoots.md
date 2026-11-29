# All but two prime factors at width four

On the cubic progression $m=83+120t$, $n=(m^3-49m)/120-2$, a lower limiting proportion exceeding **58.0578%** of the parameters $X<m\le2X$ has these two properties together:

1. The complete factorial square $((n+3)!)^2\mid(2n)!$ holds.
2. The width-four factorial square passes the full valuation comparison at every prime $p\le Y=X\log X/\log\log X$.

For each such parameter, all remaining comparisons are at prime factors of the single number $q=n+4$. At most two of its prime factors exceed $Y$, counted with multiplicity. Each remaining $p\mid q$ passes exactly when $2(q\bmod p^2)\ge p^2$. In particular, any prime factor $p>\sqrt{2q}$ forces failure. A proof of infinitely many simultaneous passes of these last tests would establish the width-four case of Erdős 727. Greater widths would remain.

The first three rows use the nine linear factors in the [width-three proof](CubicThree.md). The fourth row has $120q=F(m)=m^3-49m+240$, an irreducible cubic. For its simple prime divisors below $Y$, the mean number failing to divide $\binom{2q}{q}$ tends to
$$S_3=\sum_{j\ge3}2^{1-j}\log(1+1/j)=0.1197881111\ldots.$$
This mean counts defective primes, so it bounds the proportion of parameters with any defect in the range. Adding the proved first-three-row mean $0.2996330848\ldots$ gives the stated joint lower bound. Fixed primes cause zero limiting loss even when they divide several rows. [Rational bound](cubic_cutoff.py)

## Fourier coefficients with a moving polynomial root

In fact let $F\in\mathbb Z[X]$ be any irreducible polynomial over $\mathbb Q$ of degree $d\ge2$ with positive leading coefficient. On a fixed integer progression take $q=F(m)/D$ integral for fixed $D>0$. For $p\mid q$ let a failure mean $v_p\binom{2q}{q}<v_p(q)$. On $X<m\le2X$ the limiting mean number of failing primes $p\le Y$ is
$$S_d=\sum_{j\ge d}2^{1-j}\log(1+1/j)$$
for any $X\le Y=o(X\log X)$. In particular the formula holds for fixed subprogressions of the cubic above. Here both the polynomial and the progression are fixed before taking the limit.

Exclude the finitely many primes dividing the leading coefficient, content, discriminant, denominator or progression modulus. For all other $p$, each root $r$ of $F$ modulo $p$ is simple. In one such root class write $m=r+pk$, then $k=k_0+Lv$ on a fixed parameter progression, refining by $D$ if necessary. The step $L$ is fixed and divisible by $D$. The number of samples is $H\asymp X/p$ with a fixed implied constant. At a simple prime occurrence failure means that the fractional part of $q/p^l$ is below $1/2$ at every level $l\ge2$. Work on compact subintervals of $0<\alpha=\log_Xp<1$ away from the boundaries $d/j$. Exactly the levels $2,\ldots,j$ matter for $j=\lfloor d/\alpha\rfloor$.

Fix a nonzero integer Fourier mode at these levels. If it contains an index above $d$, its lowest such index $l$ gives a degree-$d$ leading coefficient of order $p^{d-l}$. The terms from indices at most $d$ contribute only lower-degree terms modulo one. The product of that leading coefficient in absolute value with $H^d$ grows by a power, and the coefficient itself tends to zero by a power. Dirichlet approximation followed by the Weyl inequality therefore gives $o(H)$ uniformly in the lower coefficients. The explicit choice of approximation bound is given in the [cubic calculation](CubicThree.md).

If the highest active index $l$ is at most $d$, all Taylor terms of degree at least $l$ in $F(r+pk)/(Dp^l)$ are constant modulo one on the progression for $k$. The remaining degree is $s=l-1$, with coefficient $g(r)/p$ in $v$. Here $g$ is a fixed nonzero integer multiple of $F^{(s)}/s!$, after the progression step and Fourier frequency have been included. All lower active indices have degree less than $s$. The polynomial $g$ is nonconstant of degree strictly less than $d$. For any algebraic root $\theta$ of $F$, $g(\theta)$ cannot be rational, since otherwise $F$ would divide a nonzero polynomial of smaller degree.

Let $R(T)=\operatorname{Res}_Z(F(Z),T-g(Z))\in\mathbb Z[T]$. It has no rational zero. Apart from the finitely many excluded primes, $p\mid R(g(r))$. For integers $b\ge1,e$ with $b g(r)\equiv e\pmod p$, the nonzero integer $b^dR(e/b)$ is also divisible by $p$. Its size is $O_F((|e|+b)^d)$ with the fixed Fourier mode understood. Consequently any given pair $(b,e)$ of polynomial size in $X$ accounts for $O(1)$ distinct primes in $[P,2P]$ on a fixed compact exponent band. This counting step avoids an assumption about how the roots themselves are distributed in short intervals.

For details, choose bands with $P\ge X^{\alpha_0}$ and $2P\ll X^{1-\eta}$, and let $H_0\asymp X/P$ be a common lower bound on the root-progression lengths. Fix $0<\delta<\min(\alpha_0,\eta)/4$.

* For $s=1$ the geometric sum is $o(H)$ unless $\|g(r)/p\|<X^\delta/H_0$. Such a root has $b=1$, $|e|\le2PX^\delta/H_0$, costing $O(1+PX^\delta/H_0)$ primes.
* For $s\ge2$ apply Dirichlet with $Q=\lfloor H_0^s X^{-\delta}\rfloor$. If a reduced approximating denominator $b\le X^\delta$ occurs, its least error numerator satisfies $|e|\le2P/Q$. The number of such primes is $O(X^\delta(1+P X^\delta/H_0^s))$. Otherwise the reduced denominator lies between $X^\delta$ and $Q$. The degree-$s$ Weyl inequality gives $o(H)$, uniformly in every lower coefficient, since $1/b$, $1/H$ and $b/H^s$ all have a power saving.

In either case the exceptional-prime count is smaller than $P$ by a fixed power of $X$. Even summed over the dyadic prime intervals, its total normalized incidence tends to zero. For a fixed finite trigonometric approximation to the digit box one takes the union of the exceptional sets of its finitely many modes. The uniform measure of the failing box is therefore $2^{1-j}$ after averaging prime-root incidences.

For the explicit cubic, the two low-degree numerators are constant multiples of $r$ and $3r^2-49$. The latter satisfies $T^3-147T^2-1084604=0$ in the cubic field. Indeed $r(T-98)=-720$ when $T=3r^2-49$, and the resulting polynomial has no rational root because $r$ has degree three. In degree two only a moving linear coefficient needs this estimate, as in the previous analysis of the two quadratic neighbors. [Lean resultant identity](CubicResidual.lean) · [Earlier quadratic calculation](https://github.com/kaleidoKurt/open-math-agents/blob/8afd5238ff7d3b9b1a58d21453a42326d9e651d8/research/erdos396/window-estimates/extraction/finite/four-sites/FourthSite.md)

## The prime average and the endpoints

If $\nu(p)$ counts roots, the prime ideal theorem gives $\sum_{p\le T}\nu(p)\sim\operatorname{Li}(T)$. For a nonmonic polynomial one may first pass to the integral generator given by multiplying a root by the leading coefficient. Outside a fixed finite set, degree-one prime ideals in the root field correspond to linear factors modulo $p$. The prime ideals of larger residue degree contribute $O_F(\sqrt T\log T)$ up to norm $T$, which suffices. Partial summation now gives prime harmonic mass $\log(\beta/\alpha)+o(1)$ between $X^\alpha$ and $X^\beta$. The rounding error for counting at most $d$ root progressions per prime is $O_F(\pi(Y)/X)=o(1)$. The upper strip $X<p\le Y$ contributes $o(1)$ by this rounding bound and the prime harmonic sum. [Prime ideal argument for polynomial roots](https://people.math.sc.edu/filaseta/gradcourses/TheMath784Notes.pdf)

The finitely many discriminant or progression primes fail in density zero by the fixed-prime argument for polynomial images. For $p>P_0$ the simple roots lift uniquely modulo $p^2$, so repeated factors below $Y$ have upper mean $O_F(\sum_{p>P_0}p^{-2}+\pi(Y)/X)$. For $p<X^\varepsilon$, conditional on a simple root, Hensel lifting makes the first $h-1$ further digits uniform in a full block of length $p^h$ in the original parameter. Here $p^h$ is at most the progression sample length and maximal with that property. This bounds the loss by a geometric tail tending to zero as $\varepsilon\downarrow0$, as in the width-three proof. Fixed positive band-boundary strips can then be shrunk using the bounded root count and the prime harmonic estimate. Summing the digit-box volumes proves the formula.

For the cubic application, $q\le X^3/15+O(X)$ for $X<m\le2X$. Hence $2q<p^3$ for $p>X$ and at most two prime factors, counted with multiplicity, exceed $Y$. When $p>8$ divides the fourth row, the central-binomial recurrence supplies one copy of $v_p(q)$ at the window endpoint. Only the second digit of $q$ can supply the remaining valuation. If $p^2\mid q$ that digit fails automatically. The exact criterion and the obstruction above $\sqrt{2q}$ were checked in Lean against Mathlib. [Kernel certificate](CubicResidual.lean)

The fifth through eighth rows also have irreducible numerators $m^3-49m+120j$, now with $j=3,4,5,6$. All these cubics have negative discriminant. Their unique real root is negative. A rational root would therefore give a positive integer $v$ with $v^3-49v=120j$. In the relevant range the only candidates are $9,10,11$, whose values are $288,510,792$. Hence each further row costs the same mean $S_3$, without any independence assumption. With the first three rows fully settled and the others tested through $Y$, the lower limiting proportions are:

| Width | Lower proportion |
|---:|---:|
| 4 | $>58.0578\%$ |
| 5 | $>46.0790\%$ |
| 6 | $>34.1002\%$ |
| 7 | $>22.1214\%$ |
| 8 | $>10.1426\%$ |

For a finite comparison using the parameter cutoff $p\le m$, 9,515 of the first 16,384 parameters passed the full triple and all four-row comparisons below the cutoff. Of those, 1,021 had no larger failing prime, 8,027 had one and 467 had two. These counts agree with a separate check of the complete factorial-square conditions. [Exact finite replay](cubic_cutoff.py)

The argument also applies at every fixed width $k$. Choose $d\ge2$ and distinct primes $p_i$, $1\le i\le k$. Choose a positive $C$ with $C+i\equiv p_i\pmod{p_i^2}$ for every $i$ by the Chinese remainder theorem. Every $m^d+C+i$ is then Eisenstein, so the $k$-row factorial square at $n=m^d+C$ passes all primes through $Y$ on a lower limiting proportion at least $1-kS_d$. Since $S_d<2^{2-d}/d$, this proportion can be made arbitrarily close to one for each fixed width. The remaining primes can still prevent divisibility. At the next fixed power $p=X^{1+\delta}$ the sampled interval for a single root has length below one, and neither the root count with its rounding error nor the Fourier estimate above controls those prime incidences.
