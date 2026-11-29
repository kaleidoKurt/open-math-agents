# Width four with at most one missing prime

For \(m=840t+391\), put \(n=(m^2-2521)/840\). On more than **1.676953%** of the parameters \(X<m\le2X\) in the lower limit, there exists a prime \(p\) such that
\[
                       ((n+4)!)^2\mid p(2n)!.
\]
On more than **1.090382%**, this conclusion holds with every prime up to \(X^{1/4}\) already passing the factorial comparison. The bounds concern the proportion of parameters on this progression. In particular there are infinitely many distinct endpoints at width four for which the reduced denominator of \((2n)!/((n+4)!)^2\) is either one or prime. Erdős 727 at width four asks for denominator one infinitely often. The remaining prime can grow with \(n\).

Land gave the quadratic construction for three consecutive positions. The fourth position is
\[
                  q=n+4=(m^2+839)/840=840t^2+782t+183 .
\]
The new estimate on this progression is an upper limiting mean of at most \(881/980\) prime divisors \(p>X\) of \(q\). It uses the Type I estimate of Grimmelt and Merikoski with one fixed congruence condition in their proof, and the logarithmic counting argument of Everest and Harman. The progression condition matters because the carry estimate at the original three positions uses the particular class \(391\bmod840\). [Land’s construction](https://github.com/beetree/math_erdos_727/blob/2c0f2bbbbba46f82011a232233bd0c852c197439/erdos_727_partial_proof.tex) · [Grimmelt and Merikoski, Theorem 1.4 and §5](https://arxiv.org/html/2505.00493v1#S5) · [Everest and Harman, §3](https://arxiv.org/pdf/math/0701234)

## Counting a missing prime

Let \(v_p\) denote the exponent of \(p\) and let \(C_j=\binom{2j}{j}\). For \(p>8\) dividing \(r=n+i,\ 1\le i\le4\), only this position is divisible by \(p\). From the recurrence for successive central binomial coefficients,
\[
 v_p C_n=v_p(r)+v_p C_r.
\]
The width-four deficit at \(p\) is consequently \(\max(0,v_p(r)-v_p C_r)\). Every fixed prime satisfies the entire window outside a set of density zero. This follows by pushing the parameter measure on the \(p\)-adic integers through the nonconstant polynomial \(n(t)\). Off its finite critical set the map is locally a scaled isometry. The shifted row valuations are finite and almost every output has arbitrarily many doubling carries.

For the six linear factors of the first three rows the limiting mean number of deficient prime incidences, with fixed exceptional primes omitted and their cutoff then tending to infinity, is
\[
 A=\tfrac5{12}\log 3+6S_4,\qquad
 S_j=\sum_{h\ge j}2^{1-h}\log(1+1/h).
\]
For the irreducible fourth row the corresponding mean for \(p\le X\) is \(S_2\). These results use the six signed factors, their adverse weight \(5/6\), and equidistribution at the simple roots of the fourth row. The first calculation applies to the specified class \(391\). For primes up to \(X^{1/4}\) all seven factors have mean \(S_8\) apiece. These counts allow repeated hits to be omitted only after bounding them. Beyond a fixed cutoff \(P_0\) the incidence of a squared prime divisor below \(X\) has mean \(O(1/P_0)+o(1)\) by the simple-root lift and interval counting. On the linear factors a repeated prime is \(O(\sqrt X)\). On \(q\) a prime \(p>X\) cannot repeat since \(q<X^2\) for all sufficiently large \(X\). Thus all prime deficits are one outside a set with upper density tending to zero. [Exact six-factor mean](ThreeSquares.md) · [Fourth-position mean and tails](https://github.com/kaleidoKurt/open-math-agents/blob/8afd5238ff7d3b9b1a58d21453a42326d9e651d8/research/erdos396/window-estimates/extraction/finite/four-sites/FourthSite.md)

At \(p>X\) dividing \(q\), even \(2q<p^2\), so doubling \(q\) produces zero carries. Let \(Z\) count the individual prime deficits on the parameters outside the preceding negligible exceptions, taking \(Z=0\) on the omitted set. The large-divisor bound below gives
\[
  \limsup \mathbb E Z\le A+S_2+881/980<1.966461 .
\]
The proportion with \(Z\ge2\) is at most \(\mathbb E Z/2\). To require every prime up to \(X^{1/4}\) to pass, apply the same inequality after counting each such defect twice. This adds at most \(7S_8\) to the mean. The exceptional-set limit and the rational bounds give the two stated proportions. Multiplication by the single deficient prime supplies exactly the missing valuation. The Lean certificate checks this last implication and its converse. [Rational bounds and finite replay](one_prime_width_four.py) · [Lean certificate](OnePrimeWidthFour.lean)

## Prime divisors above the parameter on a fixed progression

Write \(L=840,\ b=391,\ h=839,\ G(t)=840t^2+782t+183\). Initially weight \(m\) by a nonnegative smooth function \(w(m/X)\) supported in \((1,2)\), and normalize by its sum over \(m\equiv b\bmod L\). Denote the resulting normalized prime-divisor measure by \(\mu_X\). An occurrence of a prime \(p>X\) dividing \(G((m-b)/L)\) places one unit at \(u=\log p/\log X\), before averaging. Its first moment has upper limit at most one. Indeed \(\log q=(2+o(1))\log X\). The first powers of primes \(p\le X^{1-\eta}\) contribute \((1-\eta+o(1))\log X\) in the mean, since the quadratic root count has prime mean one and the interval errors sum to \(o(\log X)\). Let \(\eta\) tend to zero. This argument only needs an upper bound on the logarithm left for large primes.

On each fixed exponent interval \([u,v]\subset[1,49/40]\) we also have
\[
                \limsup_X\mu_X([u,v])\le 4(v-u).                 \tag{1}
\]
Here are the progression and normalization details for (1).

* To sieve divisors \(j\asymp P\) of \(q\), count matrices in Grimmelt and Merikoski §3.1 of determinant \(839\), with lower-right entry \(k=Lj\) and off-diagonal entry \(m\). The condition \(d\mid j\) means \(Ld\mid k\). Restrict the Heegner-point functional in their equation (5.1) to \(m\equiv b\bmod L\). This restriction is well defined on the orbits of \(\Gamma_0(Ld)\). Under the action of \(\left(\begin{smallmatrix}u&v\\w&z\end{smallmatrix}\right)\) the off-diagonal entry becomes \(uwA+(uz+vw)m+vzk\), where \(A\) is the upper-left entry. This is \(m\bmod L\) since \(L\mid w,k\) and \(uz-vw=1\).
* Compare the smooth count with the long count at \(X_2=K^{1/(1-\eta)}\) as in §5, where \(K=LP\). The two Haar integrals cancel for the same restricted functional. In the long count, Poisson summation on the residue classes modulo \(Lj\) gives the roots of \(G(t)\bmod j\) and the measure factor \(1/L\). Take \(D=X^{1/2-\delta}\) for the upper bound on the sieve moduli and fix small \(\delta>0\). In our range \(K\ll X^{49/40}\), so \(K\le DX^{1+\eta}\) for any sufficiently small \(\delta\) and all large \(X\). The published kernel proof uses its original group \(\Gamma_0(Ld)\). After applying its Theorem 2.1, bound the second kernel by the positive periodized kernel as in (5.3). Its weights are nonnegative, so dropping our residue selector increases that upper bound. The first kernel is bounded by summing the levels up to \(LD\), as in (5.2). With fixed \(L,h\), these estimates give the same upper error \(X^{o(1)}D\sqrt X(1+X/D^2)^\theta=o(X)\) with a power saving, using \(\theta<1/2\). Smooth weights on a fixed positive interval inside \((1,2)\) follow by rescaling the paper's \([-1,1]\) convention. [Matrix parametrization](https://arxiv.org/html/2505.00493v1#S3.SS1) · [Kernel proof of the Type I estimate](https://arxiv.org/html/2505.00493v1#S5)
* More explicitly, if \(\rho(j)\) counts the roots of \(G\bmod j\), this gives the model weight \(\rho(j)\psi(j/P)/j\), multiplied by \((X/L)\int w\). The sum of the absolute model errors for \(d\le D\), with \(d\mid j\), is \(o(X)\) with a power saving. The function \(\psi\) is a fixed smooth dyadic cutoff. Put \(F_\ell=\sum_{v\ge0}\rho(\ell^v)/\ell^v\). The local proportion removed by \(\ell\mid j\) in this model is \(g(\ell)=1-1/F_\ell\). The series \(\sum\rho(j)j^{-z}\) equals \(\zeta(z)L(z,\chi_{-839})/\zeta(2z)\) up to finitely many Euler factors. It has a simple pole with positive residue \(\kappa\) at one. At \(2\) there are no roots, at \(3,5,7\) there is one simple root at every power, and at \(839\) there is one root at the prime and none at higher powers. The good primes have \(1+\chi_{-839}(\ell)\) simple roots. These facts follow directly from \(G\) and its discriminant.
* For a squarefree \(d\), imposing \(d\mid j\) modifies the model sum to \(\kappa g(d)\int\psi(v)\,dv/v\), with error \(O_\eta(P^{-1/2+\eta}d^{-1/2+\eta})\) for fixed \(\eta>0\). Indeed its Dirichlet series uses the local ratio \((F_\ell(z)-1)/F_\ell(z)\) for each \(\ell\mid d\). On \(\Re z=1/2+\eta\) their product is \(O_\eta(d^{-1/2+\eta})\), enlarging the constant or decreasing the initial \(\eta\) as needed. The explicit good Euler factors have no zeros in this half-plane. The finitely many exceptional factors are regular there as well. Mellin inversion against the smooth weight gives the error. Summing these errors through \(D\) still gives \(o(1)\).
* Apply the Selberg upper-bound square with weights supported through \(R=\sqrt D\). The minimizing weights have magnitude at most one, so their expanded coefficients are \(O(\tau(d)^2)\), absorbed in the power-saving errors. Its denominator is \(\sum_{d\le R}\mu^2(d)\prod_{\ell\mid d}(F_\ell-1)\sim\kappa\log R\). For this asymptotic divide its Dirichlet series by \(\sum_j\rho(j)j^{-1-z}\). The quotient has an absolutely convergent Euler product near zero with value one there. Apply the positive-coefficient Tauberian theorem to the logarithmic sum. Thus \(\kappa\) cancels. Every prime \(j\asymp P\ge X\) receives weight one. The normalized count on one smooth dyadic piece is at most \((1+o(1))\int\psi(v)\,dv/v\,/\,\log R\). A smooth partition with sum one, exponent endpoints enlarged by an arbitrarily small fixed amount, and \(\delta\downarrow0\) give (1).

For \(s=49/40\), the pointwise inequality \(1\le u/s+(1-u/s)_+\) and (1) now give
\[
 \limsup_X\mu_X([1,\infty))
 \le {1\over s}+4\int_1^s(1-u/s)\,du
 ={1+2(s-1)^2\over s}={881\over980}.
\]
One may first bound the continuous weight by step functions and then refine the partition. To pass from smooth weights to the whole dyadic interval, exhaust the interval by cutoffs equal to one off endpoint strips of relative size tending to zero. At most one prime \(p>X\) divides \(q<X^2\) at each parameter. The contribution of the strips goes to zero. This finishes the large-divisor bound.

The finite replay checks \(0\le t<4096\) using the factorization of the four consecutive terms and Legendre's formula at each prime. It finds 59 full passes, 698 cases missing one prime copy, and 3,339 other cases. The first full pass has \(n=64{,}669{,}153\). The first one-copy example has \(n=1{,}892{,}493\) and is missing \(p=n+4=1{,}892{,}497\). Extending the lower bound above to denominator one requires joint information about the events at different primes. The separate first moments here only prove the claim with one possible missing copy.
