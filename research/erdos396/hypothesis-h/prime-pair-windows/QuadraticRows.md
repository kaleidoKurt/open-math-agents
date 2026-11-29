# Both quadratic factors pass the full divisibility tests

Write $C(n)=\binom{2n}{n}$. Fix a sufficiently large $t$, put $G=165^t$, and take the prime pairs of [the central-site construction](UnbalancedCenter.md). Write $z=1+2pq$ and $X=z^G$. A positive proportion of these pairs satisfy

$$
      X(z^6-1)\mid C(X+1),\qquad [X(z^6-1)]^2\mid C(X-2).
$$

In fact every prime dividing the displayed divisor pays its entire required exponent in the larger product $W=(X-1)X(X+1)$, at both endpoints. The count is relative to the specified rectangle of primes. It gives infinitely many distinct $X$. A complete three-term factorial-square conclusion at $X-2$ still requires the other prime divisors of $W$.

## Counting the primes near the parameter size

Put $\theta=1/(G+1)$, $u=1-\theta$, $b_0=u^2$. The two increasing variables range over $p\in x^\theta I$, $q\in QJ$, where $Q=x^u$. The positive widths of $I,J$ can be very small and depend on $G$. They remain fixed as $x\to\infty$. For either $H(z)=z^2+z+1$ or $H(z)=z^2-z+1$, the upper limiting proportion with *any* prime divisor of $H(z)$ in

$$
                  x^{b_0}<r<x^{1+\theta+1/G}
$$

is $O(1/G)$ with an absolute implied constant. The calculation below retains $|J|$ in its main term. This matters when comparing the estimate with the lower bound from [the smooth middle base](UnbalancedCenter.md).

In the following estimates fix a prime $p\in x^\theta I$ and a dyad $R<r\le2R$ in this range. For large fixed $G$ and then large $x$, we may take $x^{.999}\le R\le x^{1.001}$, after enlarging by fixed endpoint factors. In the Eisenstein integers a split prime is the norm $r=A^2-AB+B^2$ of a primitive generator $A+B\omega$, $\omega^2+\omega+1=0$. Each of its two roots corresponds to a prime ideal. A unit multiple gives $B\asymp\sqrt R$, $|A|\ll\sqrt R$, and the root satisfies $Bz\equiv\pm A\pmod r$ with a fixed choice of sign for the row. All prime incidences are therefore counted by the primitive lattice pairs in a region $\Omega$ with this norm bound and these coordinate bounds. The constants and the number of boundary arcs are absolute. Finite overcounting increases the upper bound. Retain the pairs with $(r,6p)=1$, which includes the primes at issue.

Apply the Selberg upper sieve to the product $qr$, omitting the primes of $6p$. If a squarefree $D\mid qr$ is supported outside $6p$, every prime of $D$ divides exactly one of $q,r$. Indeed $H(1)=1$ or $3$, while $q\equiv0$ implies $z\equiv1$. Write $D=de$, $d\mid q$, $e\mid r$. Thus $q=dv$, and $(r,6pd)=1$. For each allocation, the [root-count discrepancy estimate](BalancedQuadraticErrors.md) gives the count of its corresponding pairs as

$$
     \frac{|J|Q}{d}
     \sum_{\substack{(A,B)\in\Omega\ \mathrm{primitive}\\e\mid r,\ (r,6pd)=1}}
                 \frac1r+O_G(x^{.98}).
$$

It holds uniformly for $d,e\le x^{.001}$. Its proof uses the classical Kloosterman bound after completing the inverse phase over the first lattice coordinate. It allows composite and squareful moduli and any fixed endpoints of $J\subset[0.9,1.1]$.

For completeness, let $M=\mathrm{rad}(6pde)$ and $I_\Omega=\int_\Omega r^{-1}\,dA\,dB\ll1$. Condition on primitive pairs at every prime of $M$. At a prime $\ell\ne3$, the fraction of nonzero pairs with zero norm is $t_\ell=2/(\ell+1)$ if $\ell\equiv1\pmod3$, and $0$ otherwise. These assertions follow by counting respectively two distinct lines or no lines through the origin of $\mathbf F_\ell^2$. At $3$ one line gives $t_3=1/4$.

Remove common factors coprime to $M$ by Möbius inversion. For each such common divisor $m\ll\sqrt R$ and each eligible pair of residues modulo $M$, the two coordinates vary on a translate of the square lattice of step $Mm$. Its weighted count is

$$
 \frac{I_\Omega}{(Mm)^2}
       +O\left(\frac{1}{Mm\sqrt R}+\frac1R\right).
$$

The usual square-cell boundary estimate gives this formula for area counts on each nested norm sublevel. Partial summation gives the displayed $1/r$ weight. Summing over at most $M^2$ classes and $m\ll\sqrt R$ costs $O((M\log R+M^2)/\sqrt R)$. Completing the main Möbius sum costs $O(R^{-1/2})$. The main term of the weighted sum is consequently

$$
 \frac{I_\Omega}{\zeta(2)}
 \prod_{\ell\mid6p}(1-t_\ell)
 \prod_{\ell\mid e}t_\ell
 \prod_{\ell\mid d}(1-t_\ell).
$$

After multiplying by $1/d$ and summing allocations, the local sieve density is $g(\ell)=t_\ell+(1-t_\ell)/\ell$. At split primes it is $3/\ell+O(1/\ell^2)$ and at inert primes it is $1/\ell$. The prime number theorem in the two fixed unit classes modulo three gives the dimension-two product bound. The same bound is uniform on omitting the one extra prime $p$.

For instance, take Selberg square weights supported at $n\le y=x^{1/10000}$ and sieve primes to $y^{1/10}$. Their absolute values are at most one. The associated sieve denominator captures a fixed positive portion of its Euler product. Under inclusion probabilities $g(\ell)$, the mean logarithm of a divisor is at most $(2+o(1))\log y^{1/10}$. Markov's inequality bounds the weight excluded at $y$. The resulting upper main term is $O(|J|Q/(\log x)^2)$. In its expansion $D\le y^2$ and the number of allocations per weight pair is at most $x^{o(1)}$. For sufficiently large fixed $G$, both the discrepancy $O_G(x^{.98})$ and the weighted lattice error remain $o_G(Q/(\log x)^3)$ after summing the weights. Thus the absolute constant in the upper main term is independent of the widths of the prime rectangles. The allowable starting value of $x$ can depend on these widths.

There are $O(1+G^{-1}\log x)$ dyads in the strip. For each eligible $p$ the count of available primes $q$ is asymptotic to $|J|Q/(u\log x)$. Summing the upper bounds over these same $p$ and dividing by the actual rectangle count gives $O(1/G)$ in the limit. This also covers square divisors and the case where a prime and its complementary factor have comparable size.

## Putting the ranges together

The [outer-row digit estimates](OuterRange.md) already cover primes through $x^{b_0}$, and they cover $z-1,z+1$ in full. The [switched estimate](SwitchedQuadratics.md) bounds the additional failure loss at the primes of either quadratic row above $x^{1+\theta+1/G}$ by $O(G^2 e^{-cG})$. In its far upper range the cyclotomic remainder supplies a carry deterministically. The positive lower bound for the smooth-base proportion is independent of the sufficiently large fixed $G$. Subtracting the vanishing combined losses leaves a positive proportion where all these tests hold together.

Finally $3\mid G$, $G$ is odd, and
$$
    z^6-1=(z-1)(z+1)(z^2+z+1)(z^2-z+1)\mid z^{2G}-1.
$$
Every prime in $X(z^6-1)$ is covered, including the small primes common to two rows. This proves the displayed divisibilities. The next signed factors include $\Phi_5(z),\Phi_{10}(z)$, both quartic. [Bounds for the remaining cyclotomic factors](AllCyclotomicCofactors.md)
