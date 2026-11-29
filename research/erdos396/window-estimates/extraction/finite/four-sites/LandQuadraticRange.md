# Proven parameter-scale carry estimates on the quartic Land family

Use \(Q=1088640=840\cdot36^2\), \(a\equiv4981\bmod Q\), \(X<a\le2X\) and \(m=(a^2+515)/36\), \(N=(m^2-2521)/840\). A prime incident to one of the irreducible quadratic factors is charged if its own site \(q=N+i\) has \(v_p(C_q)<v_p(q)\). At unramified primes the site is unique. Write \(T(c)=\int_0^c2^{1-\lfloor1/z\rfloor}dz/z\). Limits below are relative to this fixed progression in each dyadic interval.

* Each of the two factors \(m+18\pm a\) contributes precisely \(T(1/4)+o(1)\) in mean from all \(p\le X\).
* Each of \(m+1,m-1,m+29,m+41\) contributes exactly \(T(1/6)+o(1)\) through \(X^{2/3}\). Through \(X\) its upper contribution is \(2T(1/4)-T(1/6)+o(1)\).
* Together with the four separate linear factors this proves a lower limiting proportion exceeding \(0.436480\) that passes all four square-window demands at **every \(p\le X\)** and at all primes of the linear factors. The only remaining possible failures occur at **at most four distinct primes** greater than \(X\), supported respectively on \(m-1,m+41,m+18+a,m+18-a\). For some fixed \(\epsilon>0\), the same truncated conclusions, with positive lower limiting proportion, can further require all these remaining primes to be \(\le X^{2-\epsilon}\).

The [signed complementary-cofactor bound](./LandSignedSieve.md) makes the last assertion explicit for actual deficient primes. With lower limiting proportion \(>0.000325\), they all lie in \(X<p\le X^{1.721}\). A [second quartic family](./LandSixLinear.md) reduces the number of possible failed primes to three and the upper cutoff to \(X^{1.604}\).

## Root progressions and the two kinds of quadratic

The site numerator is \(P_i(a)=Qq=(a^2+515)^2+36^2(840i-2521)\), which is monic quartic. Up to the fixed denominator 36, the old factors are \(a^2-d_c\) with \(d_c=-515-36c\) and \(c=1,-1,29,41\). All \(d_c<0\). The two new factors have numerator \(a^2+u a+1163=(a+u/2)^2+839\), \(u=\pm36\). All six quadratics are irreducible. At every prime outside the fixed discriminants, resultants and denominators, there are \(1+(\Delta/p)\) roots modulo \(p\) for the relevant nonsquare discriminant. Thus their mean reciprocal-prime weight on a fixed positive exponent interval is \(\int dx/x\) by Dirichlet's theorem with the prime harmonic asymptotic in fixed classes. This statement counts available roots. For \(p\le X\) the sum of their \(O(1)\) progression endpoint errors is \(O(\pi(X))=o(X)\).

Repeated large-prime powers contribute \(O(1/P)+o(1)\) beyond a fixed \(P\), since \(p^2\) divides a quadratic of size \(O(X^2)\), so \(p\ll X\), and the number of input roots modulo \(p^2\) in that factor is at most two. Fixed primes meet the full square demand with limiting probability one by the polynomial fixed-prime argument. Beyond the discriminants and resultants, \(P_i'\) is nonzero on every root. For small \(P<p\le X^\delta\), lift each input root through \(\lfloor\log_p(X/(2Q))\rfloor\) base-\(p\) digits. The proportions on the root with no carry at every inspected level are at most \(O(p^{-1}((p+1)/(2p))^{\lfloor\log_p(X/(2Q))\rfloor-1})\). Complete blocks and one additional block give this bound for the actual finite interval. Prime harmonic mass in each reciprocal band is \(O(1)\), so the total tends to zero as \(\delta\to0\). [Land's fixed-prime pullback and tail estimate](quadratic727.md) · [Irreducible-root argument for degree two](FourthSite.md)

Fix \(x=\log p/\log X\) on compact cells inside \(0<x<1\), excluding the boundaries \(x=4/j\) and \(2/3\). Set \(h=\lfloor4/x\rfloor\). The first digit of \(q\) is zero on the incident root, levels beyond \(h\) cannot carry, and on each remaining level \(j\) the test is \(\{q/p^j\}\ge1/2\). Write \(a=R+Qp t\) with \(R\in[0,Qp)\) a fixed simultaneous residue for the progression and the root at \(p\). The interval of \(t\)'s has length \(H=X/(Qp)+O(1)\). For any fixed frequency vector the phase is \(\sum_{j=2}^h k_j P_i(R+Qpt)/(Qp^j)\). Discard every integer-valued nonconstant monomial contributed by powers of \(t\) of degree at least \(j\) in the \(j\)-th term.

If any \(j\ge5\) is active, take the least such \(j\). The quartic leading coefficient is comparable in absolute value to \(p^{4-j}\), uniformly in \(R\), and its product with \(H^4\) grows as a positive power because \(jx<4\). The fourth derivative estimate gives \(o(H)\) for every root, uniformly in the other coefficients. If all active frequencies have index \(\le4\), take the largest active \(j\). The polynomial has degree \(j-1\), and its leading coefficient modulo one is
\[
 \frac{k_j Q^{j-2}}{p}
 \begin{cases}
 4R(R^2+515), &j=2,\\
 6R^2+1030, &j=3,\\
 4R, &j=4 .
 \end{cases}
\]
In each new quadratic the three numerators reduce, respectively, to \(2592R+4652u,\ -6uR-5948,\ 4R\) modulo \(p\). Each is **nonconstant linear** in \(R\). In an old quadratic the corresponding reduced numerators are \(-144cR,\ 6d_c+1030,\ 4R\). The middle numerator is a nonzero constant. [Derivative estimates](https://arxiv.org/abs/2407.02094)

## Nonconstant leading numerators

Suppose the top coefficient has residue \((AR+D)/p\), where \(A,D\) are fixed integers, \(A\ne0\), and \(R\) solves the fixed irreducible quadratic \(F(R)\equiv0\bmod p\). For each fixed nonzero integer \(v\), the log-weighted mass of exceptional roots with \(\|v(AR+D)/p\|<X^{-\kappa}\) tends to zero. Indeed in \(P<p\le2P\) such a root gives \(w\equiv v(AR+D)\bmod p\) with \(|w|\le2P X^{-\kappa}\). The nonzero integer \((vA)^2F((w-vD)/(vA))\) is divisible by \(p\), and its size is polynomial in \(X\). It is never zero by irreducibility. For \(P\ge X^\delta/2\), each \(w\) admits at most \(O_{\delta,F,A,D,v}(1)\) primes, each fixing the root outside fixed exceptions. Their contribution to the normalized root incidences in the box is \(O(X^{-\kappa}+1/P)\), since each has mass \(O(1/P)\) when \(p<X^{1-\eta}\). Summation over dyadic boxes preserves \(o(1)\).

For a linear phase this gives cancellation by the geometric series bound \(O(X^\kappa)\), taking \(0<\kappa<\eta/2\). For degree \(d=2,3\), take \(d-1\) van der Corput differences, first with any finite shift cutoff \(K\). For any fixed positive tuple of differences the remaining slope is \(d!\) times their product times the leading coefficient. The same exception estimate and geometric bound apply. The boundary cost \(K/H\) tends to zero, and the diagonal errors vanish as \(K\to\infty\) after \(X\to\infty\). Iterating Cauchy–Schwarz with the positive root weights, whose total is bounded on each compact exponent band, proves that the weighted mean of the normalized absolute phase sums tends to zero. This argument does not assert uniform cancellation at each individual root.

For an old quadratic with \(j=3\) maximal, the quadratic coefficient left after dropping integers is \(k_3 Q(6d_c+1030)/p\). The second derivative test gives \(o(H)\) if \(x<2/3\), since \(H^2/p\gg X^\eta\) on a trimmed cell. For \(x>2/3\) the extra level is omitted. Weyl therefore gives every carry coordinate for both new branches, every coordinate on either type through exponent \(2/3\), and every coordinate except 3 on the four old branches for \(2/3<x<1\). Boundary strips cost \(O_\delta(\eta)+o(1)\) by the root-mass estimate. At the endpoint \(X\), first omit \((X^{1-\eta},X]\), then let \(\eta\downarrow0\).

Integrating the carry-free hypercube gives \(T(1/4)\) with every level and \(2T(1/4)-T(1/6)\) for the upper bound after discarding the one level above \(X^{2/3}\). The union bound for six quadratics is \(6T(1/4)+4(T(1/4)-T(1/6))<0.444358\). Adding the independently computed \(0.119162\) upper bound for all four linear factors leaves more than 0.436480 using their outward rational enclosures. Fixed-prime losses vanish by the first paragraph. [Four-linear proof and checker](./LandQuartic.md) · [Rational integral bounds](./asymmetric_flanks.py)

For \(p>X\) on an old signed factor \(F=m+c=bp\), the exact second-digit expression is \(b^2/840-2cb/(840p)\). On \(X<a\le2X\) its perturbation in units of \(1/840\) is at most \(2|c|(1/9+o(1))<10\). For \(c=1\) the baseline residues are 616 or 784. For \(c=29\) the baseline is integral and the perturbation is negative, so it lies just below the integer. Both factors always pass at \(p>X\). For \(c=-1,41\) the only adverse classes are still the tabulated 64 and 32 out of 192 since the closest nonboundary residue is at least 36 away from 420 or 840. Each quadratic has positive value \(<X^2/8\) eventually, so at most one prime \(>X\) divides it. The four linear factors are already covered, including their prime factors slightly exceeding \(X\). The new \(F_+\) also passes deterministically above \(X^{3/2}\) because its baseline is 700 and its negative perturbation is \(O(1/840)\) there.

## The unresolved third coordinate

For \(2/3+\eta<x<1-\eta\) on \(R^2\equiv d_c\bmod p\), after a harmless constant the simultaneous phase with top coordinate \(k_3\ne0\) equals
\[
 t\frac{4R(R^2+515)(k_3+k_2p)}{p^2}
 +\frac{k_3Q(6d_c+1030)}p t^2 \pmod1,\qquad t\asymp X/p .
\]
The quadratic perturbation is \(O(X^2/p^3)=o(1)\), apart from its removed integer polynomial. Thus a precise sufficient new statement for the omitted coordinate is absence of positive root-harmonic mass concentrating within \(H^{-1+o(1)}\) of integers for that first coefficient. For example an \(o(1)\) mass for the inequality \(\|\cdot\|\le X^\kappa/H\) on each fixed interior cell and fixed pair \(k_2,k_3\) suffices. Writing \(R^2=d_c+pv\), its numerator modulo \(p^2\) includes \(4k_3pRv\), where \(v=(R^2-d_c)/p\) varies with the root. The prime-level norm argument only detects the fixed residue \(4k_3(d_c+515)R\bmod p\); a least residue modulo \(p^2\) of the relevant size can be as large as \(p^3/X\), already much larger than \(p\). Equidistribution of ordinary quadratic roots \(R/p\) with fixed test functions cannot be applied to this varying quotient. Smoothing the dyadic endpoint does not increase the length \(X/p\) on a single root or its curvature. [Prime-modulus root distribution](https://annals.math.princeton.edu/1995/141-2/p08) · [Uniform prime-modulus extension and large-factor results](https://arxiv.org/abs/2505.00493)

## An actual estimate above the parameter

For each of the six irreducible quadratics \(F\) on this fixed progression there is a constant \(C_F\) such that for \(0<\epsilon\le1/4\)
\[
 \limsup_{X\to\infty}\mathbb P(\exists p>X^{2-\epsilon}:p\mid F(a))\le C_F\epsilon .
\]
Here the condition on the prime is unrestricted, so this also bounds its possible failed marks. The exponent and constants pertain to a **fixed** polynomial and progression.

Absorb the progression into the parameter and divide the resulting integral polynomial by its fixed content. If \(p>X^{2-\epsilon}\), its complementary positive cofactor \(b\) is at most \(C X^\epsilon\). Let \(\nu(b)\) count roots of the resulting primitive irreducible quadratic \(f\) modulo \(b\). For each of the \(\nu(b)\) progressions of length \(O(X/b)\), primality of \(f/b\) requires absence of any prime \(\ell\le z=X^{1/256}\), \((\ell,b)=1\), dividing \(f\). Omit the fixed bad primes (including 2 and all ramification) from the sieve. At every other \(\ell\) the removed residue proportion is \(g(\ell)=\nu(\ell)/\ell<1\). At squarefree \(d\) coprime to \(b\), the Chinese remainder theorem gives error \(O(\nu(d))\) on each progression.

For clarity, the elementary Selberg upper-bound sieve with level \(D=X^{1/8}\) bounds the main term on one progression by \(O((X/b)\prod_{\ell\le z,\ \ell\nmid b}(1-g(\ell)))\). Indeed its denominator is the sum over squarefree \(d\le D\), supported on the sieve primes, of \(\prod_{\ell\mid d}g(\ell)/(1-g(\ell))\). Under the associated independent inclusion probabilities \(g(\ell)\), the expected \(\log d\) is at most \(2\sum_{\ell\le z}(\log\ell)/\ell\sim2\log z\), so at least half the full Euler product remains after restricting to \(d\le D\). The standard minimizing Selberg weights have modulus at most one; this follows directly by multiplying the residual denominator at \(D/d\) by the local Euler factors for divisors of \(d\), which only gives terms already present at \(D\). Squaring the weights costs \(O(D^{2+o(1)}\nu(b))\) for all root progressions at \(b\). This uses the elementary divisor bound on \(\nu([d,e])\). Summing the errors through \(C X^\epsilon\) gives \(o(X)\).

In the main term, the full unramified product is \(O_F(1/\log z)\) since \(\nu(\ell)=1+(\Delta/\ell)\) with nonsquare \(\Delta\). The remaining positive sum satisfies
\[
 \sum_{b\le C X^\epsilon}\frac{\nu(b)}b
       \prod_{\substack{\ell\mid b\\\ell\ {\rm good}}}(1-g(\ell))^{-1}
 \ll_F \log(2C X^\epsilon).
\]
Bound this sum by its Euler product. Its first-order prime terms are \(\nu(\ell)/\ell\), and the \(O_F(1/\ell^2)\) terms converge. At the finitely many bad primes the root counts \(\nu(p^j)\) are bounded as \(j\) varies, by completing the square at the fixed nonzero discriminant, or are eventually constant by a simple root condition; the local series converge. This proves the claimed \(O_F(\epsilon)\) upper limiting fraction. Removing these exceptional parameters on the four residual quadratic factors leaves positive lower density when \(\epsilon\) is sufficiently small. The estimate has no specified useful constant for a macroscopic band such as \(X<p<X^{3/2}\), and it does not condition on third-level carries. Fixed-modulus CRT and splitting classes decide which roots are possible, without giving counts of quadratic values with a superparameter prime in the required short parameter sample.
