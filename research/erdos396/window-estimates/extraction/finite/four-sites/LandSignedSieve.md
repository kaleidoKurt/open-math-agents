# Large prime divisors of a fixed quadratic in assigned residue classes

Let \(F\) be a fixed irreducible quadratic, of positive leading coefficient and nonsquare discriminant. Work on a fixed parameter progression on which its values are integers, with dyadic parameter size \(X\). Write \(\chi\) for its quadratic splitting character. Fix \(M\) and a set \(E\) of units modulo \(M\). Suppose the conductor of \(\chi\) does not divide \(M\). For every fixed \(0\le u<v<1\), the upper limiting **mean incidence** of prime divisors \(p\equiv E\bmod M\) of \(F\), whose complementary factor has size in \([X^u,X^v]\), is at most
\[
 \frac{|E|}{\varphi(M)}\,2\log\frac{1-u}{1-v}. \tag{1}
\]
Multiplicative constant changes in the ends are allowed. This gives \(-2(|E|/\varphi(M))\log(1-\beta)\) for \(p>X^{2-\beta}\), \(0<\beta<1\). The bound also holds with \(E\) all units regardless of the conductor condition. It concerns incidence at the parameter scale and uses an upper-bound sieve alone.

Include the primes of the progression, numerator and denominator, discriminant, leading coefficient, \(2M\), and content in a fixed bad set. On progressions modulo high fixed powers of these primes, freeze all their valuations of \(F\). Classes with one valuation at least \(k\) have total limiting mass \(o_k(1)\), since a fixed nonzero quadratic has finitely many roots in \(\mathbf Z_\ell\) and their Haar measure is zero. The number of candidate primes in the stated range on any one parameter is bounded (indeed at most one eventually for \(v<1\)). It therefore suffices to prove the same uniform limiting bound on every remaining fixed progression and send \(k\) to infinity. Refine the fixed moduli if necessary. On each write \(F=v_0 f(t)\), where \(v_0\) is a fixed positive bad-prime product, the polynomial \(f\) has integral coefficients, and \(f(t)\) has no bad prime divisor and has a fixed invertible residue \(c\bmod M\). Such integral coefficients follow by taking the parameter step divisible by \(v_0\) times all original denominators. This refinement only brings in primes already in the bad set.

Let \(\nu(b)\) count roots of \(f\bmod b\). At every good prime \(\nu(\ell^j)=\nu(\ell)=1+\chi(\ell)\) for \(j\ge1\). At the bad primes all these counts are zero. Switch \(p\) to its complementary cofactor \(b=f(t)/p\), ignoring the fixed factor \(v_0\) at the ends. The restriction on \(p\) becomes \(b\equiv cE^{-1}\bmod M\), a set \(E'\) with the same cardinality. No distribution of prime moduli on root intervals is assumed in this switch.

On each root \(r\bmod b\), sieve \(f(r+bj)/b\) for prime values. For \(\ell\nmid b\), the local fraction removed is \(g(\ell)=\nu(\ell)/\ell\). For \(\ell\mid b\), the root is simple and
\[
 f(r+bj)/b\equiv f(r)/b+f'(r)j\bmod\ell .
\]
Exactly one residue is removed, giving \(g_b(\ell)=1/\ell\), while \(g_b(\ell)=g(\ell)\) at the other primes. For a squarefree modulus \(d\) there are at most \(2^{\omega(d)}\) roots, with CRT progression-count error bounded by this number.

Set \(h_b=g_b/(1-g_b)\) locally, extend multiplicatively to squarefree integers, and put \(G_b(R)=\sum_{d\le R}\mu^2(d)h_b(d)\). The Selberg square majorant for primes exceeding \(R\) has main term equal to the progression length divided by \(G_b(R)\). Its weights, indexed by \(d\le R\), have absolute value at most one. Indeed the explicit minimizing weight at \(d\) has magnitude \(\prod_{\ell\mid d}(1-g_b(\ell))^{-1} G_{b,(d)}(R/d)/G_b(R)\), where the numerator sum omits primes in \(d\). Expanding the local product gives only terms already present in \(G_b(R)\). Squaring these weights and applying the CRT error over each of \(\nu(b)\) roots gives total error \(O(\nu(b) R^2 X^{o(1)})\) when \(R\) is a fixed power of \(X\). For \(X^u\ll b\ll X^v\), take \(R=X^{(1-v)/2-\eta}\). The summed error is \(o(X)\), and \(p>R\) for all these incidences.

Let \(G\) be the same denominator using the unchanged \(g\) at all primes. Define
\[
 A(b)=\prod_{\ell\mid b}\frac{1-1/\ell}{1-\nu(\ell)/\ell}.
\]
Then \(1/G_b(R)\le A(b)/G(R)\) whenever \(\nu(b)>0\). At any changed prime \(h=(\nu/\ell)/(1-\nu/\ell)\ge h_b=1/(\ell-1)\). With the other local weights held fixed, the ratio \((S(R)+h S(R/\ell))/(S(R)+h_b S(R/\ell))\) is at most \((1+h)/(1+h_b)\) because \(S(R/\ell)\le S(R)\). Apply this inequality one prime at a time.

The two logarithmic sums have the **same** positive constant \(C_f\):
\[
 G(R)\sim C_f\log R,\qquad
 \sum_{\substack{b\le B\\b\bmod M\in E'}}\frac{\nu(b)A(b)}b
 \sim \frac{|E'|}{\varphi(M)}\,C_f\log B .
\]
To see this, take the Euler products for \(\sum_d\mu^2(d)h(d)d^{-z}\) and \(\sum_b\nu(b)A(b)b^{-1-z}\). After factoring out \(\zeta(1+z)L(1+z,\chi)\), their remaining products converge absolutely near \(z=0\). Their values there agree prime by prime, since \(1+A(\ell)\nu(\ell)/(\ell-1)=1+h(\ell)\). Both residues are positive. For a nonprincipal character \(\psi\bmod M\), the corresponding second product has factors \(L(1+z,\psi)L(1+z,\psi\chi)\) and an absolutely convergent product near zero. Both characters are nonprincipal by the conductor hypothesis, so this twist stays bounded as \(z\downarrow0\). Character orthogonality followed by Karamata's Tauberian theorem for positive measures at the points \(\log b\) gives the two asserted asymptotics. Equivalently, for any such positive measure with Laplace transform \(\sim C/z\), the rescaled positive measures \(d\mu(Tt)/T\) converge vaguely to \(C\,dt\), by the continuity theorem for Laplace transforms. [Tauberian theorem](https://mathweb.ucsd.edu/~lni/math257/Tauberian-Theorem.pdf)

Summing the main terms, dividing by the parameter count, taking \(X\to\infty\) and then \(\eta\downarrow0\), bounds a slice \([u,v]\) by \(2(|E|/\varphi(M))(v-u)/(1-v)\). Subdivide the slice, use the level appropriate to each upper endpoint, and pass to the integral \(2\int_u^v dt/(1-t)\). This proves (1). The finite local conditioning preserves its universal constant.

## Application to the \(s=18,\ D=-839\) Land quartic

Use the [four-site small-prime calculation](./LandQuadraticRange.md). At \(p>X^{2-\beta}\), \(0<\beta<1/2\), only \(m-1,\ m+41,\ m+18-a\) can fail. Their adverse fractions among the 192 units modulo 840 are \(1/3,1/6,1/6\). The three relevant splitting characters are attached to \(-479,-1991,-839\), each with a conductor prime outside 840. Hence the upper limiting summed deficiency at these high primes is at most \(-(4/3)\log(1-\beta)\). The relative lower dyadic fraction that passes at every \(p\le X\), at every prime on every linear factor, and at every \(p>X^{2-\beta}\) is at least
\[
 0.436480+\tfrac43\log(1-\beta).
\]
At \(\beta=1/4\) this exceeds \(0.052903\). At \(\beta=279/1000\) it still exceeds \(0.000325\); every possible remaining failure therefore lies in \(X<p\le X^{1.721}\) for a positive proportion of the parameters. All four quadratic branches may carry a remaining prime in this interval.

## Upper bounds for an oscillating carry mark in the middle range

These estimates apply to both quartic pencils. Write \(F=bp\) for the raw quadratic value, and \(F'\) for the other factor of the site \(q=FF'/840\) (the prime denotes the complementary factor here). On a local progression in the proof of (1), the raw \(b\) differs from the switched cofactor by a fixed factor. Exponent bands, length fractions and logarithmic upper bounds are consequently unaffected. Write \(t=\log b/\log X\).

* For a new quadratic \(F_\pm=m+s\pm a\) and \(1/2<u<v<2/3\), the upper limiting incidence on \(u<t<v\) with a **failed second-level carry** is at most \(\int_u^v dt/(2-3t)\). This strictly lowers the unmarked switching bound on every interval inside \(1/2<t<3/5\), corresponding to \(7/5<\log_X p<3/2\).
* For any quadratic \(F\) and \(2/3<u<v<3/4\), the upper limiting incidence with a **failed third-level carry** is at most \(\int_u^v dt/(3-4t)\). If an old quadratic has a deterministic adverse second level only on a fraction \(\alpha\) of prime classes, its complete-defect incidence is at most \(\alpha\int_u^v dt/(3-4t)\), provided the stated conductor condition holds. Both estimates strictly improve their unmarked (respectively class-restricted) counterparts for \(2/3<t<5/7\), or \(9/7<\log_X p<4/3\).

For the second level on a new factor use the exact phase \(b^2/840\mp 2ab^2/(840F(a))\). On the continuous parameter interval \(X<a<2X\), the nonconstant term is monotone and has size comparable to \(L=b^2/X\) and first derivative comparable in absolute value to \(L/X\). Its second derivative is \(O(L/X^2)\). For the third level use the phase \(b^3 F'(a)/(840F(a)^2)\). Its size is comparable to \(L=b^3/X^2\), its derivative is comparable to \(L/X\) and its second derivative is \(O(L/X^2)\). These estimates follow directly from \(F(a),F'(a)=a^2/(2s)+O(a)\); for the second-level calculation differentiate \(a/F(a)\). All constants are uniform for \(b\) in the stated bands. For either phase, integration by parts on each fixed nonzero Fourier mode gives relative discrepancy \(o(1)\) as \(L\to\infty\), uniformly also in a constant phase offset. Weyl approximation to the interval with fractional part below \(1/2\) proves that the failed set has continuous length \((1/2+o(1))X\). Monotonicity bounds its number of interval components by \(O(1+L)\).

On every \(b\)-root and every CRT sieve modulus, the progression discrepancy on this union increases by at most \(O(1+L)\) times the prior single-interval error. Thus the complete Selberg remainder on an upper cofactor exponent \(v\) is \(O(X^{v+o(1)}R^2(1+\sup L))\), while the main term has an additional factor \(1/2+o(1)\). Take \(R=X^{(2-3v)/2-\eta}\) for the second level and \(R=X^{(3-4v)/2-\eta}\) for the third. All other Euler constants, restrictions on \(b\bmod M\), exponent slicing, and fixed progression refinements are exactly as in (1). This proves the two signed estimates. In their respective band the inequality against the unmarked integral is \(1/(2-3t)<2/(1-t)\) or \(1/(3-4t)<2/(1-t)\). Near \(p=X\) the available sifted range collapses in this argument. The results supply an actual carry estimate on two interior bands, without treating the carry as independent of primality.
