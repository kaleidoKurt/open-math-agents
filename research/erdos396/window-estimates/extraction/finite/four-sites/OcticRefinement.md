# Three additional carry levels on the octic progression

Fix \(T\equiv12709,13211,38629\), or \(39131\bmod 51840\), taking one class at a time. Put
\[
 A(T)=73T^2-7093,\quad a=A(T)/180,\quad m=(a^2-109)/12,\quad
 N=(m^2-73)/24,\quad C(n)=\binom{2n}{n}.
\]
Among \(X<T\le2X\) in the chosen class, a lower limiting proportion greater than **0.90841460950** satisfies
\[
 v_p(N+i)\le v_p(C(N+i))\qquad(0\le i\le3,\ p\le T).
\]
Every sufficiently large parameter in the class also passes every prime \(p>(a+13)/2\). These are proportions of parameters on the fixed progression. [Splitting and upper cutoff](./Splitting.md) · [Original carry estimate](./CarryBudget.md)

## Retaining three more levels

The eight quadratic factors \(F_r=A(T)-180r\), \(r\in\{\pm5,\pm7,\pm11,\pm13\}\), previously retained carry levels \(2,4,6,8\) and all available levels above 8. Write \(x=\log p/\log X\). Each factor can also retain level \(j\in\{3,5,7\}\) when \(x<(j-1)/j\).

Indeed let \(V=(A^2-109\cdot 180^2)^2\). Up to one fixed denominator and an additive constant this gives each site. For \(d=2,4,6\), reduction of \(V^{(d)}/d!\) modulo \(F_r\) is the rational constant
\[
 c_{r,d}=\sum_{\substack{d\le i\le8\\ i\ {\rm even}}}
  {i\choose d}[T^i]V\,\left(\frac{7093+180r}{73}\right)^{(i-d)/2}.
\]
All 24 constants are nonzero by direct rational arithmetic. Substituting the fixed progression scales each derivative by a nonzero rational factor, so the residue remains nonzero outside a finite set of primes. [Rational verifier](./octic_budget_refined.py)

On a fixed exponent cell away from every threshold, write the progression variable as \(s=R+pu\), where \(R\) is a root modulo \(p\). The interval in \(u\) has length \(H\asymp X/p\). Let \(P(s)=N+i\) after integral parametrization on a fixed refinement. In the joint Weyl test the phase is \(\sum_j k_jP(R+pu)/p^j\). The previous proof treats a nonzero frequency above level 8, and any largest active frequency \(j\le8\) having a nonconstant derivative residue. Consider the remaining case, where the largest active index is one of the newly retained \(j=d+1\). All coefficients of degree at least \(j\) are integers and can be removed. The coefficient of \(u^d\) modulo one is
\[
 \frac{k_j}{p}\frac{P^{(d)}(R)}{d!}.
\]
Every lower level contributes an integer to that coefficient. Its reduced denominator is exactly \(p\), by \(k_j\ne0\) and the nonzero residue just checked. This argument also applies when \(c_{r,d}\) is nonintegral, by excluding its fixed numerator and denominator primes. Weyl's inequality for the exact denominator \(p\) bounds the normalized sum by
\[
 \ll_{d,\epsilon} H^\epsilon
    \left(p^{-1}+H^{-1}+p/H^d\right)^{1/2^{d-1}} .
\]
This tends to zero uniformly in the root since \(p/H^d\ll X^{(d+1)x-d}\), and the exponent is bounded away from zero on the negative side. Thus all retained levels are jointly uniform in the root-weighted mean. Threshold strips have arbitrarily small limiting reciprocal-prime weight. The fixed primes, repeated prime powers and small-exponent tail are covered by the original estimate. [Davenport–Browning, Lemma 3.1](https://assets.cambridge.org/97805216/05830/excerpt/9780521605830_excerpt.pdf)

Let \(v(x)=\#\{b\in\{2/3,4/5,6/7\}:x<b\}\). On \(8/(h+1)<x<8/h\), the eight factors now have no retained carry on a fraction \(2^{8-h}/(16\cdot2^{v(x)})\). Each of the other six factors contributes \(2^{8-h}/128\). Since each irreducible factor has mean prime-root multiplicity one, subtracting the first moment gives the lower bound
\[
 1-\sum_{h=8}^{\infty}2^{8-h}\int_{8/(h+1)}^{8/h}
  \left(\frac8{16\cdot2^{v(x)}}+\frac6{128}\right)\frac{dx}{x}.
\]
The verifier encloses this expression in \((0.90841460950,0.90841460952)\) using rational arithmetic, the positive power series for \(2\operatorname{arctanh}((z-1)/(z+1))=\log z\), and a geometric tail after \(h=60\). This bounds the first-moment expression, while the true passing fraction may be larger. [Rational verifier](./octic_budget_refined.py)

## Restricting which factors can fail at the upper end

A lower limiting proportion greater than **0.17739** also has the following property. Any deficiency at a prime \(p>T^{1.97}\) is supported on one of
\[
 A^2-180^2\cdot97\quad\text{at }N+3,\qquad
 A^2-180^2\cdot193\quad\text{at }N+1 .
\]
There are at most two distinct such primes on each of these factors.

To see this, the other twelve factors are fixed irreducible quadratics in \(T\). For any one of them, the complementary-factor sieve bounds the upper limiting fraction carrying a prime \(p>X^{2-\delta}\) by \(-2\log(1-\delta)\) for fixed \(0<\delta<1\). The estimate applies on each fixed progression, allows fixed integer contents, and permits unrestricted prime classes without a conductor hypothesis. Since \(T\ge X\), it bounds the loss for the stricter requirement that every prime divisor of the twelve factors be at most \(X^{1.97}\). Taking \(\delta=3/100\) and summing the twelve marginal losses leaves at least \(0.90841460950+24\log(0.97)>0.17739\). The two remaining quartics have size \(O(T^4)\), whereas three primes greater than \(T^{1.97}\) have product greater than \(T^{5.91}\). [Complementary-factor estimate, equation (1)](https://github.com/kaleidoKurt/open-math-agents/blob/33e4391eb30e09d6f036ea936afb6a8334f70889/research/erdos396/window-estimates/quartic/LandSignedSieve.md)

For either quartic the standard switch has no long progression in the intervening prime range. At \(p\asymp X^t\), \(1<t\le2\), its complementary factor has size \(\asymp X^{4-t}\). The original root progression has length \(O(X^{1-t})\), and the switched root progression has length \(O(X^{t-3})\) before adding any sieve modulus. A high derivative estimate on one such progression cannot average the carry marks. The full four-site infinitude question remains open.

## A sharper deterministic cutoff on one progression

On \(T\equiv1309211\bmod3991680\), all sufficiently large parameters pass every prime
\[
  p>\sqrt{7(m-7)/4}=\bigl(\sqrt{7/48}+o(1)\bigr)a .
\]
The lower proportion \(0.90841460950\) through \(T\) continues to hold, since the proof works after any fixed refinement.

This class imposes \(T\equiv13211\bmod51840\), \(T\equiv1\bmod7\), and \(T\equiv2\bmod11\). Thus \(7\mid a+11\) and \(11\mid a-13\) by the formula for \(a\), and both integers are even. On the original class the fixed divisors of \(a-r\), for \(r=-13,-11,-7,-5,5,7,11,13\) in order, are \(36,2,6,4,18,16,12,2\). On the refinement every one of the eight factors has a fixed divisor at least 4. All their prime divisors are at most \((a+13)/4\) for large \(a\), as are the primes on the four new quadratics by their fixed divisors of at least 800. [Exact class and fixed-divisor check](./octic_budget_refined.py)

For the two remaining factors put \(F=m+1\) or \(F=m-7\). Above the displayed cutoff \(p^2>m+1\) for large \(m\). When \(p\mid F\), only one carry is needed. Write \(l=F/p\). For \(F=m+1\) the relevant second-level fraction is \(l^2/24-(m+1)/(12p^2)\), where \(l^2\equiv0\bmod24\) and the subtracted quantity lies in \((0,1/2)\). For \(F=m-7\) it is \(l^2/24+7(m-7)/(12p^2)\), where \(l^2\equiv16\bmod24\) and the added quantity lies in \((0,1/3)\). Both fractional parts exceed one half. These two cases finish the deterministic proof.

Simple prime defects really occur on each quartic in the middle range. At \(T=142309\), \(p=157976209\) divides \(m-7\) to exponent one and gives no carry at \(N+1\). At \(T=1283291\), \(p=10232255191\) divides \(m+1\) to exponent one and gives no carry at \(N+3\). Both examples belong to the original four progressions. [Prime and digit certificates](./octic_budget_refined.py)
