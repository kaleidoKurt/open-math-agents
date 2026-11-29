# Four split levels of a rational cubic away from the midpoint

If a rational cubic splits over the rationals at four distinct levels in arithmetic progression, none of the four can be its inflection value or a critical value. Moreover, fixing the position of the inflection value relative to the four levels leaves only finitely many possibilities up to rational translation and scaling of the input and affine rescaling of the output. A finite descent excludes 177 of the 210 specified shapes below at every height. Whether any four split levels exist remains open in this investigation. [Centered obstruction](CubicFour.md)

Translate to the inflection point and make the cubic monic, giving $f(X)=X^3-AX$. Write the levels as $(h+i)D$, $0\le i\le3$, with rational $h$ and $D\ne0$. A rationally split fiber at $B$ has square discriminant $4A^3-27B^2$, including zero. This follows directly from the roots $x,y,-x-y$ and their differences.

## An inflection level among the four

Three levels $0,D,2D$ already preclude splitting. Indeed their three squared discriminants, after dividing by $9D^2$, would be rational squares $r^2,s^2,t^2$ with differences $r^2-s^2=3$ and $r^2-t^2=12$. Then $(X,Y)=(r^2-5,rst)$ lies on $Y^2=X^3-39X-70$. Anna Antoniewicz computed its rational points in *On a family of elliptic curves*, p. 30. All affine points have ordinate zero. Thus $t=0$ since $r^2\ge12$ and $s^2\ge9$. This requires $r^2=12$, impossible over the rationals. Any four-term progression containing zero contains $0,D,2D$ up to reflection. [Antoniewicz’s calculation](https://www2.math.ethz.ch/EMIS/journals/UIAM/PDF/43-21-32.pdf) · [Lean deduction from the rational-point list](CubicShapeObstruction.lean)

There is also a short verification of this curve’s rank. Shift the abscissa by five to get $y^2=x(x-3)(x-12)$. Its coefficients $(a,b)$ in $y^2=x^3+ax^2+bx$ are $(-15,36)$, and its 2-isogenous curve has $(30,81)$. In the standard 2-isogeny descent the first image contains classes $1,3$ and is positive. Class 2 would give $N^2=2U^4-15U^2V^2+18V^4$ for coprime $U,V$, impossible modulo 8. Thus its order is two. The second image contains $1,-3$. Class $-1$ would give $N^2=-U^4+30U^2V^2-81V^4$. Reduction modulo 3 forces $3\mid U$. When $3$ divides $U$ exactly once the right side has valuation three. When $9\mid U$, division by 81 gives a nonsquare modulo 3. Since only classes $\pm1,\pm3$ are available, the second image also has order two. The rank formula gives rank zero. At the good primes 5 and 7 the point counts are 4 and 8, leaving precisely the four rational points of order dividing two. [Silverman and Tate, Chapter III](https://link.springer.com/book/10.1007/978-3-319-18588-0)

## A repeated root among the four

A split fiber with a repeated root $c$ has $A=3c^2$ and $B=\pm2c^3$. The case $c=0$ leaves only one real split level. For $c\ne0$, scaling and reflecting make the critical level $1$ in the coordinate $b=B/(2c^3)$. Every other split fiber satisfies $|b|\le1$ and $(1-b^2)/3$ is a rational square. Thus the four normalized levels are $1,1-d,1-2d,1-3d$, where $0<d\le2/3$. Set $H=2/d$. Dividing the three squares by $d^2$ gives
$$H-1=3s^2,\qquad 2(H-2)=3t^2,\qquad H-3=u^2.$$
The point $(2(H-2),6stu)$ then satisfies $Y^2=X^3-4X$. Every rational affine point has $Y=0$. The verifier checks the same two-isogeny and good-reduction bounds independently. Since $H\ge3$, this forces $u=0$, $H=3$ and $(3s)^2=6$, impossible. Consequently all twelve roots of any candidate are simple. The preceding section also ensures they are nonzero. [Mordell–Weil data for 64.a3](https://www.lmfdb.org/EllipticCurve/Q/64/a/3) · [Algebraic certificate](CubicShapeObstruction.lean)

## An effective test for a specified shape

Take $h=a/b$ in lowest terms with $b>0$. Divide each discriminant by $(3D/b)^2$. The four rational squares then have the form $K-c_i$, with $c_i=3(a+ib)^2$ and the same $K$. For three distinct constants $l<m<n$ let $d=m-l$, $e=n-l$. The resulting point on $y^2=x(x-d)(x-e)$ has $x=K-l\ge e$ and $y^2=(K-l)(K-m)(K-n)$. If the rational group has exactly four points, only $x=e$ can work. This still requires both $e$ and $e-d$ to be integer squares.

The verifier translates each possible two-torsion point to the origin and applies 2-isogeny descent. For coefficients $(a_2,a_4)$ and each signed squarefree divisor $u$ of $a_4$, a necessary condition on the image class is the existence of coprime $M,N$ for which
$$uM^4+a_2M^2N^2+(a_4/u)N^4$$
is a square. It tests the real sign and the two affine charts modulo specified prime powers, since one of $M,N$ is a unit locally. Each eliminated class has an explicit local obstruction. Upper bounds on the two image sizes with product four certify rank zero. Counting the reduced groups at distinct good primes bounds rational torsion, using only injection on prime-to-characteristic torsion. No search for generators enters the calculation.

Use reflection to identify $h$ and $-3-h$. Among the 210 reduced fractions $-3/2\le h\le8$ with $b\le8$, the earlier ratio-three obstruction excludes nine. The discriminant test excludes 168 others. The script prints all 33 undecided fractions. The first nonnegative integer left is $h=5$. [Exact verifier](cubic_shapes.py)

## Finiteness at every fixed shape

In fact, fix any rational ratio $\rho\notin\{0,1,-1\}$. There are only finitely many pairs of rationally split fibers $B,\rho B$ with $B\ne0$, up to multiplying all their roots by a common rational scalar.

Use the Eisenstein coordinates of the centered proof. For chosen roots let $z,z'$ be their nonzero elements in $K=\mathbb Q(\sqrt{-3})$, and set $u=z'/z$, $v=-uz/\bar z$. The same expansion now gives
$$u^3v^3-\rho(u^3+v^3)+1=0.$$
Over an algebraic closure this curve is the cyclic cover $u^3=(\rho v^3-1)/(v^3-\rho)$. Its six zeros and poles are simple and distinct. This proves irreducibility and shows all six are totally ramified. The cover is unramified elsewhere, including infinity. Riemann–Hurwitz gives $2g-2=-6+6\cdot2=6$, so the smooth projective curve has genus four. By Faltings it has only finitely many $K$-points. For each $(u,v)$ the quotient $z/\bar z=-v/u$ is fixed. Any two choices for $z$ then differ by a rational factor, as their ratio is fixed by conjugation. This proves the assertion. [Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*](https://link.springer.com/article/10.1007/BF01388432)

Four distinct levels contain two with distinct, nonzero absolute values. A fixed shape fixes their ratio, and after these fibers have been chosen the other two levels are determined. This proves the finiteness assertion for every fixed shape. It gives no effective list for the 33 undecided cases. A single suitable cubic could still furnish infinitely many parameters for the factorial-square question. A separate cubic already supplies a quantitative width-three theorem. [Positive-density construction](CubicThree.md)
