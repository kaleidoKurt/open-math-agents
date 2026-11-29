# Splitting both roots of a pentagonal pencil

Write \(x^2=24n+c\), where \(c=1-24h\), \(0\le h\le3\). These are the four translates retaining seven ordinary square-discriminant rows in \(0\le i<19\). Consider positive unbounded integral solutions of

\[
 x+s=a u^2,\qquad x-s=b v^2,\qquad s^2=24j_0+c.
\]

Here \(s>0\) is integral and \(a,b\) are the positive squarefree parts. The displayed system in the question gives exactly these squareclasses, since \(A(x+s)\) and \(B(x-s)\) are squares. Changing the sign of \(s\) exchanges the two rows. With \(24AB\) a square one has \(ab/24\) a rational square, so \(n-j_0=w^2\) with \(w=\sqrt{ab/24}\,uv\). Also \(x\) is coprime to six. Even without assuming the integrality of \(j_0\) initially, the identity \(x^2-s^2=24w^2\) forces an integral \(s\) to be odd and prime to three, by the parities of the 2- and 3-adic valuations. Hence \(s^2\equiv1\pmod{24}\) and \(j_0\) is integral. The case \(s=0\) with \(ab\) nonsquare has no positive solutions.

**Sharp row counts.** On these conics, the largest number of width-19 rows with a rational polynomial factorization into factors of size \(O(\sqrt n)\) is respectively **11, 10, 10, 10** for \(h=0,1,2,3\). The same maxima hold if \(ab/24\) is allowed any positive squareclass while \(j_0\) remains integral and the Pell slope remains nonsquare. Thus the best conic here leaves eight rows requiring separate control of possible primes larger than \(\sqrt{2n}\). The original \(c=-23\) translate leaves at least nine. The previously examined norm-164 conic splits twelve and leaves seven. These counts refer to rational functions regular in the conic coordinates, with fixed rational coefficients. An individual integer value may factor further. [Earlier two-pencil criterion](TwelveRows.md)

## The exact fiber test

Eliminating \(x\) gives the nonsingular affine conic \(a u^2-b v^2=2s\). Fix \(i\) and put \(d=24i+c\). If \(d=r^2\), then \(24(n-i)=(x-r)(x+r)\). At a nonsquare \(d\), work over \(K=\mathbb Q(\sqrt d)\) at the branch \(x=\sqrt d\). The two adjoining square roots have radicands

\[
 U=(s+\sqrt d)/a,\qquad V=(-s+\sqrt d)/b,\qquad UV=(d-s^2)/(ab).
\]

The fiber is irreducible over \(\mathbb Q\) if and only if none of \(U,V,UV\) is square in \(K\). Indeed the degree of a point above \(x^2=d\) is then eight, which is the full geometric fiber degree. All points are simple in this case. The two points at infinity on the conic are conjugate since \(a/b\) is nonsquare, so a rational regular unit has equal orders at both and hence is constant. Thus a simple transitive zero divisor precludes every nontrivial rational polynomial factorization on this conic.

Each failed irreducibility test gives explicit balanced factors. Write \(ab/24=\ell\gamma^2\) with squarefree positive \(\ell\) and \(w=\gamma uv\), so \(n-j_0=\ell w^2\). The product test \(UV\in K^2\) says \(\ell(i-j_0)\) or \(\ell d(i-j_0)\) is a rational square. The first factors via \(w\pm t\); the second uses \(w\pm t x\), since the ratios of the values of \(w^2\) and \(x^2\) at that row are squares. The coefficients of \(n\) do not cancel in this last difference because \(s\ne0\). Each factor is \(O(\sqrt n)\).

For the test \(U\in K^2\), its norm forces \(R^2=s^2-d\) for some rational \(R\). Equating rational and irrational parts of a square in \(K\) shows that \(2a(s+R)\) or \(2a(s-R)\) must be a rational square. This condition is also sufficient. In fact if \(C=s\pm R\) and \(k^2=2aC\), then

\[
 (x+C-ku)(x+C+ku)=x^2-d.
\]

The analogous test for \(V\) replaces \(s,a,u\) with \(-s,b,v\). If \(j_0\) is integral the norm condition forces \(j_0-i=6t^2\) for an integer \(t\), since \(R^2=24(j_0-i)\). These are all the extra fibers available from the square-root cover, including factorizations beyond an initially guessed completing square.

## Global enumeration for integral branch sites

For \(0\le j_0\le18\), \(s\) is one of \(1,5,7,11,13,17,19\). Test the four necessary rational squares

\[
 d,\quad \ell(i-j_0),\quad \ell d(i-j_0),\quad 24(j_0-i).
\]

For unknown \(\ell\) only the positive squarefree parts of the finitely many nonzero \(i-j_0\) and \(d(i-j_0)\) that are positive can contribute an extra row. All other \(\ell\) retain only the first and fourth tests, which are already included in the bound at \(\ell=1\). A square Pell slope, \(\ell=6\), has only finitely many integral solutions because a fixed nonzero difference of squares is involved. In these finite tables, every possible 11-row result has \(\ell=1\). At \(h=0\) it requires \(s=7,j_0=2\). At \(h=1,2,3\) it requires \(s=11,j_0=h+5\) and the putative extra site has \(d=-23\).

That last site never splits on an integral orbit. Since \(R=12\), using \(u\) would require \(a=46\), then \(b=69\), forcing the common prime 23 to divide \(2s=22\). Using \(v\) would require \(b=2\) and \(a=3\); the equation \(3u^2-2v^2=22\) has no solution modulo 121 because \(3/2\) is a quadratic nonresidue modulo 11. The product test also fails there. The replay independently tests all possible integral squareclasses when \(\ell=1\): they are \(a=gh,\ b=6g/h\) for \(h\in\{1,2,3,6\}\) and squarefree \(g\mid s\). A seed is listed for each soluble case, with an explicit modulus obstruction for every discarded pair. A seed generates an infinite orbit by multiplying in the real quadratic field by a sufficiently high power of a norm-one Pell unit to preserve the fixed congruences.

There is a bound uniform in \(j_0>18\). The second test is negative, and the third needs \(d<0\), possible only in the first \(h\le3\) offsets. At most two consecutive such tests can pass: if \(\ell\) is even then \(j_0-i\) is even; if \(\ell\) is odd, every such \(j_0-i\) lies modulo 8 in \(\{0,4,7\ell\bmod8\}\), which contains no three consecutive residues. Indeed \(-d\equiv7\pmod8\), and removing odd squares preserves its residue. The fourth test gives at most one further row because consecutive positive values \(6t^2\) differ by at least 18. Two rows are possible only for \(j_0=24\), at offsets 0 and 18. Only \(h=2,s=23\) supports that branch site; the two possible negative cross rows then require incompatible squareclasses \(\operatorname{sf}(47\cdot24)=282\) and \(\operatorname{sf}(23\cdot23)=1\). Thus at most ten rows split for every translate with \(j_0>18\). A negative branch site does not arise here since \(s^2\ge1\) and \(c\le1\).

The upper bounds ten in the shifted cases are attained: for \(h=1,2\) one may take \(s=1,a=2,b=3\), and for \(h=3\) take \(s=7,a=14,b=21\). [Exact finite replay and root-square tests](./fibers.py)

## Arithmetic cost on the attaining eleven-row ray

Take \(U+W\sqrt{24}=(5+\sqrt{24})^k\), \(x=7(2U^2-1)\), \(n=(x^2-1)/24\). Then

\[
 x+7=14U^2,\qquad x-7=21(4W)^2,\qquad n-2=(14UW)^2.
\]

The seven ordinary offsets are \(0,1,2,5,7,12,15\) and the second square splits \(2,3,6,11,18\). The eight residual rows are \(4,8,9,10,13,14,16,17\). For \(p>\max(36,\sqrt{2n})\) dividing any residual row, \(n\bmod p=i<p/2\) and no higher level can carry. Thus such a prime is fatal. Irreducibility identifies the eight rows on which this construction supplies no balanced factors. It makes no primality prediction about their observed values.

The square row has only quarter-sized growing pieces \(U,W\), each counted twice. For any other ordinary half \(x-r\), a further linear split requires at least one square among \(a(r+s),\ b(r-s),\ ab(r^2-s^2)\), by the same biquadratic point test over \(\mathbb Q\). Exactly the two half rows \(r=\pm7\) pass. For each new row \(i=2+t^2\), \(t=1,2,3,4\), its \(d\) is positive nonsquare and the individual radicands \(U,V\) over \(\mathbb Q(\sqrt d)\) have strictly negative norm. The point field on each fixed half \(14UW=\pm t\) therefore has degree four, excluding a further split. In total there are **twenty** half-sized irreducible factors on the ten nonsquare balanced rows, before arithmetic residue restrictions. On a fixed Pell subprogression, any such half-sized integer factor can be given an arbitrarily large fixed divisor: pick a sufficiently large base index, impose congruence to its factor value, and return to its Pell-coordinate residues by a period of the invertible recurrence. For primes outside those fixed divisors this reduces the coefficient of \(\sqrt n\) by any prescribed constant. It does not reduce its power of \(n\) or give the needed carry. Higher-index Pell reparametrizations and other integral factorizations require a separate argument.

There is also a hard constraint at the supposedly cheapest row. Every sufficiently large prime \(p>(2n)^{1/5}\) dividing \(UW\) makes row 2 fail. At such a prime the row needs two carries. The first two levels and all levels from five on contribute zero, and the fourth level is zero as well. Specifically, for \(U=pb\) its fractional part at that level is \(1/6+o(1)\), since \((196b^4)/24\equiv1/6\pmod1\) and \((b,6)=1\). For \(W=pb\) the level-four expression is an integer plus a positive \(o(1)\), since \(336^2/24\) is integral. The infinite family supplies neither the required fifth-root smoothness of \(UW\) nor the remaining carry tests. [Independent exact square-row carry formula](SquareCarries.md)

The fiber tests above also apply to rational \(s\) after clearing denominators. The numerical maxima above concern integral \(j_0\). When \(j_0\) is integral, rational \(s\) is automatically integral. Arbitrary rational nonintegral branch sites can have extra configurations; the integer-spacing argument does not cover them.

There is still a finiteness theorem for rational centers. For a fixed squareclass \(\ell\), every extra nonbase row with discriminant \(d_i\) forces \(s^2-d_i\) to lie in one of the fixed rational-square classes \(1,-6\ell,-6\ell d_i\). For any three distinct extra rows and three chosen classes \(C_i\), the cover \(y_i^2=(s^2-d_i)/C_i\) of the \(s\)-line has degree eight. Over the algebraic closure the six finite simple roots are disjoint, giving three independent square classes, with ramification index two at these six points and no ramification at infinity. Riemann–Hurwitz gives \(2g-2=-16+6\cdot4=8\), so \(g=5\). Faltings' theorem and the finite number of branches therefore give only finitely many rational \(s\) with at least ten split rows in this construction at each fixed \(\ell\), including the requested \(\ell=1\). This argument does not enumerate the possible nonintegral centers. [Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*](https://geodesic.mathdoc.fr/item/IM_1983__73_143051/)
