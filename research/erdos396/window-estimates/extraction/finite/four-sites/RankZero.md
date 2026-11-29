# One quadratic factor survives every simultaneous split

Let \(a=AT^2+B\), with rational \(A\ne0,B\), and \(m=(a^2-109)/12\). If both \((a+6)^2-73\) and \((a-6)^2-73\) split into rational quadratic polynomials, the quartic \(12(m+1)=a^2-97\) is irreducible over the rationals. The statement also covers all quadratic substitutions with a linear term, by completing the square over the rationals. This identifies a remaining factor in the four-site construction even if one varies the substitution over all rational choices. Integer values of this factor can still have small prime divisors.

Write \(q,r\in\mathbb Q^\times\) for the two splitting parameters. Matching coefficients of the exchanged quadratic factors gives
\[
(q-1/q)(r-73/r)=24,\qquad 4B=(q+1/q)(r+73/r).
\]
Indeed for \((AT^2+C)^2-73\) the factors must be exchanged by \(T\mapsto-T\). Both fixed factors would be even and would split \((AS+C)^2-73\) over \(\mathbb Q\). An odd factor of degree one is impossible because 73 is nonsquare. After rescaling the exchanged factors, write them as \(AT^2\pm sT+v\). Then \(R=C-v\ne0\), \(2C=R+73/R\) and \(s^2=-2AR\). The two values of \(R\) have square ratio, so they can be written \(qr,r/q\). [Simultaneous splitting and the integral example](Splitting.md)

Put \(u=(q-1)/(q+1)\). The equations exclude \(q=\pm1\) and \(u=0,\pm1\). There is a rational \(w\) with
\[
w^2=9u^4+55u^2+9,\qquad
B^2=\frac{(1+u^2)^2w^2}{u^2(1-u^2)^2}.
\]
If \(B^2-97\) is a square, multiplying by the square \((1-u^2)^2/u^2\) and using \(x=u+1/u\) gives a rational \(v\) with
\[
v^2=9x^4-60x^2+388.
\]
With \(s=3x\) and \(t=3v\), this requires \(t^2=s^4-60s^2+3492\). Define \(U=2(t+s^2)-60\), \(V=2sU\). Direct expansion gives
\[
V^2=U^3+120U^2-10368U.
\]
Here \(U\ne0\), since \(t=30-s^2\) would give the constant term 900 in place of 3492. Consequently \((U/4,V/8)\) would be a finite rational point with nonzero first coordinate on
\[
E:\quad y^2=x^3+30x^2-648x .
\]

In fact \(E(\mathbb Q)=\{\mathcal O,(0,0)\}\). For the standard two-isogeny descent on \(y^2=x^3+ax^2+bx\), let \(d\) range over squarefree divisors of \(b\), of either sign. A class in the descent image requires
\[
N^2=dM^4+aM^2e^2+(b/d)e^4,\qquad \gcd(M,e)=1.
\]
The identity and rational two-torsion give the squareclasses of 1 and \(b\). The dual curve has coefficients \((-2a,a^2-4b)=(-60,3492)\). Negative \(d\) are impossible there by the real sign. The table gives a modulus with no primitive local solution for each further class. At a prime power at least one of \(M,e\) is a unit, so it suffices to set each in turn equal to one and enumerate the other residue. [Two-isogeny formula and homogeneous spaces, §2](https://www.imsc.res.in/~anupdixit/rankproblem.pdf) · [Integer verification](rank_zero.py)

| Curve | Classes excluded and corresponding moduli | Image |
| --- | --- | --- |
| \(E\) | \((-6,81),(-3,64),(-1,64),(2,32),(3,81),(6,32)\) | \(1,-2\) |
| Dual | \((2,16),(3,16),(6,9),(194,16),(291,16),(582,9)\) | \(1,97\) |

The product of the two image sizes is four, giving rank zero by the descent formula. The reductions of \(E\) at its good primes 5 and 7 contain two and six points respectively, including infinity. Prime-to-5 torsion injects at 5, while any 5-primary torsion injects at 7. Thus the rational two-torsion already accounts for all the rational points.

It follows that \(B^2-97\) cannot be square. The same even-polynomial factorization argument, now with 97 in place of 73, makes this square a necessary condition for reducibility of \((AT^2+B)^2-97\). This proves the claim.

## How many rational splitting parameters are available

The curve parametrizing the simultaneous splittings, \(E_0:Y^2=X^3+55X^2+81X\), has rank exactly one over \(\mathbb Q\). On this curve the only candidate squareclasses are \(1,-1,3,-3\). Modulo 8 eliminates \(-1,3\), and \((-3,15)\) supplies \(-3\). On its dual, the only possible classes are the four positive squarefree divisors of \(2701=37\cdot73\), giving rank at most one by the same descent. The good reductions at 5 and 7 have orders four and twelve. Thus the torsion has order dividing four. There is only one rational point of order two since 2701 is nonsquare. A rational half of \((0,0)\) would have \(X^2=81\) by the doubling formula, but neither \(X=9\) nor \(X=-9\) gives a rational point. The point \((-3,15)\) therefore has infinite order.

In particular, among rational \(u=U/V\) of height \(\max(|U|,|V|)\le H\) in lowest terms, the number of splitting parameters is \(O(\sqrt{\log(2H)})\). Indeed they give points with \(X=9u^2\), whose logarithmic height is at most \(2\log H+\log9\). On a fixed elliptic curve this height differs from twice the canonical height by a bounded amount. The canonical height on a rank-one group grows quadratically in the multiple of a generator.
