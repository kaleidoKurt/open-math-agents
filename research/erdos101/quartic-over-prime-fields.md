# A characteristic obstruction to the four-line conjecture

For every prime \(p>3\), let \(T_p=\{(x,x^4):x\in\mathbb F_p\}\). No five points are collinear. Its number of four-point lines is exactly

\[
L_4(T_p)=\frac{(p-1)\,[p+1-6(1+\chi_p(-2))]}{24},
\]

where \(\chi_p\) is the quadratic character. In particular \(L_4(T_p)/p^2\longrightarrow 1/24\) as the characteristic tends to infinity. The ambient plane has \(p\) marked points. This example tests which steps of a proposed proof of the real conjecture can use only incidence counting. It complements the characteristic-two example in the anchored construction.

## Count

A vertical line contains one point. Intersections with a nonvertical line are roots of \(X^4-mX-b\). Four distinct abscissae \(a,b,c,d\) form a four-point line exactly when their sum and their second elementary symmetric sum vanish. In odd characteristic those equations are equivalent to

\[
a+b+c+d=0,\qquad a^2+b^2+c^2+d^2=0.
\]

After quotienting nonzero tuples by common scaling, they define a smooth conic in a projective plane. To see that it has \(p+1\) points, put \(a=x+y,b=x-y,c=-x+z,d=-x-z\). Its equation becomes \(2x^2+y^2+z^2=0\). The squares and the set of \(-2\) minus a square each have \((p+1)/2\) elements, so a projective point with \(x=1\) exists. Lines through this point parametrize the conic, with the tangent corresponding to the point itself.

For the equality \(a=b\), the remaining roots satisfy \(c+d=-2a\), \(cd=3a^2\). Necessarily \(a\ne0\), so this removes \(1+\chi_p(-2)\) projective points. The six choices of an equal pair remove disjoint sets. A triple repetition forces \(12a^2=0\), and two repeated pairs force \(4a^2=0\). Both would give the zero tuple for \(p>3\). Each surviving projective solution gives \(p-1\) ordered affine tuples, and the 24 orderings of a four-element set give the same line. This proves the count.

## Consequences for attempts on the real problem

The normalized count is bounded away from zero even in unbounded characteristic. A uniform proof based on combinatorial incidence identities that hold over all sufficiently large prime fields would also apply to these examples. For any fixed \(r\) their rich-line graphs violate the many-centers sparsity conclusion for a sufficiently small fixed density threshold and all sufficiently large \(p\). The proof uses triangle removal, common-neighbor counting, and radial thinning, all of which apply to this cap-four configuration over a field.

On the same quartic over the reals the sum-of-squares equation forces all four abscissae to vanish. Ordinary integer lifts of the finite-field points on this quartic lose those quadruple incidences.

There is a further obstruction to a finite forbidden-configuration proof. Fix \(m\) and any \(\delta<1/24\). For all sufficiently large primes, \(T_p\) exceeds density \(\delta\), yet **each of its subsets on at most \(m\) points has an exact complex characteristic-zero realization of its collinearity pattern**. The realization can depend on the subset.

To prove this, list all patterns on at most \(m\) labeled points. For each pattern, impose the determinant equations for its collinear triples. Also impose \(zD-1=0\), where \(D\) is the product of all abscissa differences and the determinants of all noncollinear triples. The abscissae of \(T_p\) are distinct. These integer polynomial systems therefore encode its small subconfigurations faithfully. For any pattern with no complex solution, the Nullstellensatz gives an identity expressing 1 in the generated ideal. The finitely many coefficients in this identity can be chosen rational by solving a rational linear system of the same degree. Clearing denominators gives a nonzero integer in the integral ideal. Such a pattern is impossible in every prime characteristic outside the finite set dividing that integer. Taking the union of these exceptional primes over the finite list proves the assertion.

In particular, a uniform-density argument that forces a bounded collinearity pattern impossible even over the complex numbers cannot work. A real argument could use ordering or a pattern realizable over the complex numbers alone. The conclusion concerns bounded restrictions of \(T_p\). It gives no simultaneous complex or real realization of the entire finite-field configuration.

Direct enumeration of every line determined by two graph points gave the formula for all primes \(5\le p\le199\). The counts for \(p=5,7,11,17,101,199\) are respectively \(1,2,0,4,425,1650\).
