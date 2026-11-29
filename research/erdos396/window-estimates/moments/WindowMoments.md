# The first R moments of failed prime tests in consecutive windows

Write $C_m=\binom{2m}{m}$. Fix distinct nonnegative offsets $a_1,\ldots,a_L$, an integer $R\ge2$, and a real scale $X$. Count failed tests at these sites by
$$
 Z(n)=\sum_{i=1}^L \#\{p\le X^{1/R}:v_p(n+a_i)>v_p(C_{n+a_i})\}.
$$
Here and below $p$ is prime and the average is over positive integers $n\le X$. Put $T(R)=\sum_{h\ge R}2^{1-h}\log(1+1/h)$ and $\lambda=LT(R)$. For every $1\le r\le R$,
$$
 \lim_{X\to\infty}X^{-1}\sum_{n\le X}(Z(n))_r=\lambda^r,
 \qquad(z)_r=z(z-1)\cdots(z-r+1).
$$
The same formula holds on a dyadic interval and with local cutoffs $(n+a_i)^{1/R}$. These are the first $R$ factorial moments of a Poisson variable. The finite-moment result gives explicit two-sided bounds for the probability of zero. Higher moments in general would involve moduli larger than the averaging interval.

## Joint digit distribution below the product threshold

Assign $d$ distinct primes to any $d$ labeled sites, allowing repeated sites. Fix compact intervals of exponents $\log p_i/\log X$ inside single open bands $(1/(h_i+1),1/h_i)$. Assume their upper endpoints sum to less than one. In the incidences $p_i\mid n+a_i$, all coordinates
$$
 \{(n+a_i)/p_i^{j+1}\},\qquad 1\le j<h_i,
$$
are jointly uniform on their product torus in the limit, in the sense of marked sums divided by $X$. Their joint mass is the product of the logarithmic harmonic masses of the chosen intervals. This applies also when only some of the incidences carry a Fourier frequency.

The divisibility conditions select a single residue modulo $\prod p_i$. The zero frequency therefore contributes $X/\prod p_i+O(1)$ per tuple. The aggregate error is $o(X)$ by the strict exponent inequality. Excluding coincident primes affects the product of harmonic masses by $o(1)$, since the prime ranges have positive lower exponents.

For each fixed nonzero Fourier mode choose a prime variable $q$ with a nonzero frequency. Subdivide into dyadic boxes, write $q\asymp Q$, and fix all other primes. Put $P_0=\prod_{p_i\ne q}p_i$ and $T=X/(P_0Q)$. The additive phase increment of the CRT progression has the form
$$
 F(q)=Aq+P_0\sum_{j\ge1} b_j q^{-j}.
$$
The offsets only change its initial phase. Take the smallest $s$ with $b_s\ne0$, and put $C=P_0/Q^s$. Uniformly on the boxes there is a fixed $\delta>0$ such that $Q,T,TC\gg X^\delta$, since $TC=X/Q^{s+1}$ and the prime stays in the interior of its band.

Choose $0<\epsilon<\delta/4$, $U=\lfloor T X^{-\epsilon}\rfloor$. If $\|F(q)\|>1/(4U)$, the geometric sum along the progression is $O(U)$, uniformly in its actual length. The proportion of resonant integers $q$ is bounded by a constant times
$$
 (QU^2)^{-1}\sum_{Q<q\le2Q}\left|\sum_{1\le t\le U}e(tF(q))\right|^2 .
$$
This positive majorant permits summing over all integers in the box. On expansion the diagonal and differences $v\le U X^{-\epsilon}$ cost $O(U^{-1}+X^{-\epsilon})$. For larger differences $X^{\delta-2\epsilon}\ll vC\ll X$. At any fixed derivative order $k\ge3$, the derivative of $vF(q)$ has constant sign and magnitude comparable to $vC/Q^k$ throughout the box once $X$ is large. The first inverse power dominates the higher powers and the linear term disappears. Choose $k$ large enough that $X/Q^k\ll X^{-\delta'}$ uniformly for some $\delta'>0$. The derivative estimate of Arias de Reyna, with second term controlled by $vC/Q^k$ and third term by $(vC)^{-1}$, gives
$$
 Q^{-1}\left|\sum_{Q<q\le2Q}e(vF(q))\right|\ll X^{-c}.
$$
All constants and the positive exponent may depend on the fixed frequency and compact cells. The first term of the derivative estimate also saves a fixed power as $Q$ does. This bounds the resonant proportion by a negative power of $X$. Summing the absolute geometric sums over all tuples in the box now costs $O(X^{1-c'})$. The number of boxes is polylogarithmic. Weyl's criterion gives the assertion. [Arias de Reyna, explicit derivative estimate](https://arxiv.org/abs/2407.02094) · [Two-prime resonance argument](TwoLargeMarks.md)

## From digits to moments

First count the simple deficiency $p\mid m,\ p\nmid C_m$. In the interior of band $h$ the units residue vanishes and no position above $p^h$ can carry, since $p^{h+1}>2(X+\max_i a_i)$ eventually. Kummer's formula therefore makes the zero-carry condition a half-interval on each of the $h-1$ coordinates. Its volume is $2^{1-h}$. Expanding a falling factorial selects ordered distinct incidences. Except at a finite set of primes dividing differences between offsets, one prime cannot hit two distinct sites. On a finite collection of trimmed bands these observations and the torus law give product moments. They apply at order $r=R$ since trimming the upper edge at $1/R$ leaves a strict product margin. Removing the trimming in finitely many bands costs $o_{\eta\to0}(1)$ by prime harmonic mass. On fixed bands the count at any site is bounded because the product of its prime divisors is at most $X+O(1)$.

For completeness, the discarded small-prime tail tends to zero in $L^r$ for each fixed $r$. In a term of its $r$-th power there are at most $r$ distinct primes. For primes in bands $h_i\ge H\ge 2r$, inspect the lowest $\lfloor h_i/r\rfloor$ positions, including the zero units residue. Their joint modulus is at most $X$. For odd $p$, at most $(p+1)/2$ digits at each remaining position can avoid a carry. The CRT and complete-period counting bound the normalized count by
$$
 2\prod_i p_i^{-1}(2/3)^{\lfloor h_i/r\rfloor-1}.
$$
Repeated labels and positions cost a constant depending only on $L,r$. A repeated prime can be bounded using its test at just one site. At two the simple no-carry event for a positive even site is empty. The prime harmonic mass of every band is bounded uniformly, by Mertens' estimate because the upper endpoint is at most the square of the lower endpoint. The geometric tails thus tend to zero. This argument also gives uniformly bounded $r$-th moments for the whole simple count.

For every fixed prime, the full valuation deficiency has density zero by the digit count in the pinned Lean proof. Beyond a fixed bound $B$, the difference from simple failure at site $m$ is supported on $p^2\mid m$. The $r$-th moment of $\sum_{p>B}1_{p^2\mid m}$ tends uniformly to zero as $B$ grows: group its expansion by distinct primes, whose squared product divides $m$. Counting multiples in an initial segment bounds each normalized term by a constant times $\prod p^{-2}$. Translation and the triangle inequality handle any fixed finite window. Hölder's inequality now gives convergence of the full factorial moments. One can change $X^{1/R}$ to $m^{1/R}$ by restricting to $n\ge\delta X$ and discarding a constant-ratio strip of vanishing prime harmonic mass; the same tail argument applies to the omitted initial segment, or one may sum dyadic intervals. [Bounded-prime Lean proof](https://github.com/kaleidoKurt/open-math-agents/blob/e611d276a4610dd7425af0529f5418a5742bb904/proofs/Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R2.H3.R1.H2.lean) · [Kummer's formula in this setting](https://arxiv.org/abs/1909.03903)

## Consequences for eighteen and nineteen consecutive factors

Put $S_j(x)=\sum_{r=0}^j(-x)^r/r!$. Finite inclusion–exclusion sandwiches the lower and upper limiting fractions of $Z=0$ between the odd and even members of $S_{R-1}(\lambda),S_R(\lambda)$. These intervals use the full valuation comparisons at every prime through the indicated threshold.

| Length | Through $X^{1/4}$ | Through $X^{1/5}$ |
| --- | --- | --- |
| 18 | Between 40.29% and 42.60% | Between 69.799% and 69.805% |
| 19 | Between 37.87% and 40.73% | Between 68.418% and 68.426% |

The same bounds hold for the truncated descending-product test at the endpoint. Outside a finite set of primes the central-binomial recurrence transfers the valuation at the unique multiple to the endpoint; the differences at the remaining fixed primes have density zero. The moving-prime tests above the cutoff can still fail. [Fixed-offset transfer](https://github.com/lefttosolve2/open-math-agents/pull/57180) · [Exact rational certificates](window_moment_bounds.py)

The cubic polynomial gives a stronger lower bound further into the next band. For nonnegative integral $z$,
$$
12\,1_{z=0}\ge(1-z)(z-3)(z-4)
=12-12z+5(z)_2-(z)_3.
$$
Indeed this is equality at $z=0,1,3,4$ and the right side is negative at all other nonnegative integers. For $1/4<c<1/3$ the first three moments still apply, with $\lambda=L[T(4)+\log(4c)/4]$. The resulting lower bound is $(2-\lambda)(\lambda^2-3\lambda+6)/12$. It exceeds 0.00910 for 18 consecutive positions through $X^{8/25}$ and 0.01011 for 19 positions through $X^{5/16}$. The cube-root threshold for 18 positions has $\lambda>2$. At $\lambda=2$, a positive-integer law supported at 1 and 4, with masses $2/3,1/3$, has the requisite three factorial moments. Adding an independent Poisson variable of mean $\lambda-2$ gives the same obstruction for every $\lambda\ge2$. Additional joint information is necessary there. [Rational certificate](window_moment_bounds.py)
