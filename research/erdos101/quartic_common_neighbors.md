# Common four-line neighbors on finite-field quartics

Two distinct marks are adjacent if their line contains four distinct marks. A common neighbor of marks on one native four-point carrier is external if it lies outside that carrier.

* In the full graph of any quartic polynomial over \(\mathbb F_q\) of characteristic greater than three, **each** native four-point carrier has at least \(q/16-(49/16)\sqrt q-28\) external neighbors common to all four marks.
* In the graph of \(x^4\) over \(\mathbb F_p\) with the origin deleted, **every** set of \(t\) distinct marks, however chosen, has \(p/2^t+O(t\sqrt p)\) common four-line neighbors for \(1\le t<\log_9(p/4)\). The implicit constant is absolute, including for growing \(t\). The graph has \(\sim p^2/24\) native carriers, yet every nonidentity central projectivity centered at a retained mark has at most 16 graph-to-graph matches.
* Another cap-four planar configuration in characteristic three has fixed positive carrier density, linear common neighborhoods for every native triple, and **no** outside common neighbor for any native quadruple.

## Arbitrary quartic and a prescribed carrier

Scale the ordinate to write \(F(X)=X^4+A X^3+B X^2+C X+D\). For distinct parameters \(a,r\), let \(\ell_{a,r}(X)\) be their secant. Exact division gives
\[
 \frac{F(X)-\ell_{a,r}(X)}{(X-a)(X-r)}
 =Q_{a,r}(X)=X^2+(A+a+r)X+B+A(a+r)+a^2+ar+r^2 .
\]
The residual discriminant is
\[
 D_a(r)=A^2-4B-2A(a+r)-3a^2-2ar-3r^2.
\]
The original graph is cap-four. Its pair \(a,r\) belongs to a four-carrier exactly when \(D_a(r)\) is a nonzero square and \(Q_{a,r}(a)Q_{a,r}(r)\ne0\). For fixed \(a\) discard \(r=a\), the roots of \(D_a\), and the roots of \(Q_{a,r}(a),Q_{a,r}(r)\) as polynomials in \(r\). The three polynomials are quadratic with respective leading coefficients \(-3,1,3\), so at most seven values are discarded.

Fix the four abscissae \(S\) of a native carrier. Expand \(H(r)=\prod_{a\in S}(1+\chi(D_a(r)))\), with \(\chi\) the quadratic character extended by zero. For nonempty \(I\subseteq S\) put \(P_I=\prod_{a\in I}D_a\). If \(P_I=cG^2\) for \(G\in\mathbb F_q[X]\) and \(c\in\mathbb F_q^\times\), then \(c\) is a square. For proper \(I\), evaluate at any omitted \(b\in S\). At \(r=b\) each relevant residual has the other two distinct native abscissae as roots, so all \(D_a(b)\) are nonzero squares. For \(I=S\), the leading coefficient \((-3)^4\) is a square. Thus every such term makes a nonnegative contribution to \(\sum_r H(r)\).

All remaining terms satisfy the quadratic Weil bound \(|\sum_r\chi(P_I(r))|\le(2|I|-1)\sqrt q\). This bound allows repeated polynomial roots and uses the number of distinct geometric roots. The empty term contributes \(q\), and the sum of the 15 possible loss factors is \(\sum_{j=1}^4\binom4j(2j-1)=49\). Away from the at most 28 discarded values, \(H(r)/16\) is exactly the indicator of a common four-line neighbor, and its value everywhere is between zero and one. All four members of \(S\) have been discarded. This gives the first claim. [Weil, *On some exponential sums*](https://doi.org/10.1073/pnas.34.5.204) · [Explicit character-sum statement, Theorem 3.7](https://people.cs.uchicago.edu/~laci/papers/span1.pdf#page=14)

## The pure quartic, with logarithmically growing sets of marks

Let \(p>3\) be prime. For \(a\ne0\) we have
\[
       D_a(r)=-3(r-\zeta a)(r-\zeta^{-1}a),\qquad
       \zeta+\zeta^{-1}=-2/3,\qquad s=\zeta^2\in\mathbb F_{p^2}^\times .
\]
The two roots are distinct since the discriminant of \(3X^2+2X+3\) is \(-32\). Regard \(D_a\) as the directed edge \(\zeta^{-1}a\longrightarrow s\zeta^{-1}a\) in the disjoint cycles of multiplication by \(s\) on \(\mathbb F_{p^2}^\times\). Distinct \(a\)'s give distinct starting vertices and distinct directed edges. If their product is a square over the algebraic closure, every vertex of these edges has even incidence count. Each chosen edge then forces the next edge in its cycle: the terminal vertex must also be the starting vertex of a chosen edge. Hence the selected edges contain an entire cycle. Conversely a full cycle has even incidence at each vertex. This argument also counts directed cycles of length two correctly.

In particular any nonempty set of fewer than \(\operatorname{ord}(s)\) such quadratics has a product which is not a constant times a square. Also \(s+s^{-1}=-14/9\). An element of order \(1,2,3,4\) has this sum respectively \(2,-2,-1,0\); none is possible for \(p>7\). Thus the same conclusion always covers four arbitrary distinct nonzero marks when \(p>7\).

For an explicit growing range, let \(u=-7+4\sqrt{-2}\in\mathbb Z[\sqrt{-2}]\), so \(|u|=9\) in the complex embedding. The numbers \(u/9,\bar u/9\) solve \(9X^2+14X+9=0\) and reduce to \(s,s^{-1}\) after choosing a square root of \(-2\) in \(\mathbb F_{p^2}\). The complex number \(u/9\) has infinite multiplicative order: otherwise its sum with its inverse, the noninteger rational \(-14/9\), would be an algebraic integer. If \(s^j=1\) then \(p\) divides
\[
              2\cdot9^j-u^j-\bar u^j ,
\]
a positive integer at most \(4\cdot9^j\). It follows that \(\operatorname{ord}(s)\ge\log_9(p/4)\).

Now let \(T=\{(a,a^4):a\in\mathbb F_p^\times\}\), and fix any \(t\) distinct marks with \(1\le t<\operatorname{ord}(s)\). In the character expansion on these \(t\) discriminants, the only main term is the empty term. The normalized total Weil error is at most
\[
  2^{-t}\sum_{j=1}^t\binom tj(2j-1)\sqrt p
       =(t-1+2^{-t})\sqrt p .
\]
The deletion of 0 requires also excluding \(r=0\) and the roots of \(Q_{a,r}(0)=a^2+ar+r^2\), at most \(1+2t\) further candidates. Thus, if \(N(S)\) is the number of common neighbors in the punctured graph,
\[
 \left|N(S)-p/2^t\right|
 \le (t-1+2^{-t})\sqrt p+9t+1 .                         \tag{1}
\]
All tested marks themselves are excluded. Formula (1) holds for every \(t<\log_9(p/4)\), and independently for \(t=4\) when \(p>7\). Throughout that logarithmic range the right side is \(o(p/2^t)\) uniformly as \(p\to\infty\), since \(2^t\le(p/4)^{\log_9 2}\) and \(\log_9 2<1/2\).

The punctured graph has exactly
\[
 \frac{(p-1)(p+1-6(1+\chi_p(-2)))}{24}
    -\mathbf1_{p\equiv1\pmod3}\frac{p-1}{3}\sim p^2/24
\]
four-carriers. The first term counts the full quartic by Vieta's equations, and the subtracted lines through the origin have three nonzero solutions to \(x^3=m\). Its scalings act transitively on the retained marks, each of which has \(\sim p/6\) native spokes. A nonidentity projectivity centered at a retained mark has at most 16 matches: a projectivity preserving \(Y^4=X^3Z\) must be \(\operatorname{diag}(1,a,a^4)\), whose possible nonidentity centers are the deleted origin and a point at infinity. For all other maps, restriction of the transformed quartic equation to the parameter \(r\) gives a nonzero polynomial of degree at most 16. Consequently only \(O(1/p)\) of the four-spoke subsets at each retained center admit even one move on each spoke by the same central map. This is the case of genuine native carriers, with all six directed move choices allowed per spoke. Thus positive carrier density and simultaneous common neighbors even for every tested set of logarithmically many marks coexist with sparse projective star compatibility in unbounded characteristic. [Earlier exact carrier count](quartic-over-prime-fields.md) · [Stabilizer, matches and four-spoke count](four-spoke-compatibility.md)

## A planar characteristic-three construction that distinguishes triples from quadruples

Let \(V=\mathbb F_{3^k}\) as an \(\mathbb F_3\)-space, \(k\ge3\). Represent each nonzero \(\mathbb F_3\)-ray \(x\) by the point \([x:x^3:x^9]=[1:x^2:x^8]\) over \(\mathbb F_{3^k}\). The representation distinguishes exactly the rays, and a spanned line consists exactly of the four rays in the two-space generated by its endpoints. Indeed any plane-line equation gives a nonzero linearized polynomial in \(x\) of degree at most nine, hence a kernel of dimension at most two, and each two-space generated by endpoints is in the kernel. [Full construction](fixed_cross_ratio_sections.md)

Delete the rays of a codimension-two subspace \(W\subset V\). The remaining rays split according to the four projective directions of their image in \(V/W\); each part has \(h=3^{k-2}\) elements, so \(n=4h\). For rays in different parts the span maps isomorphically onto \(V/W\), so its four rays all survive, one per part. For two distinct rays in the same part, their two-space loses its unique ray in \(W\) and the line has only three remaining marks. Hence the genuine four-line adjacency graph is complete four-partite and there are precisely \(h^2=n^2/16\) four-carriers. At **every** such carrier:

* Each pair has \(n/2\) common neighbors and \(n/2-2\) outside the carrier.
* Each triple has \(n/4-1\) common neighbors outside the carrier.
* No vertex outside the carrier is adjacent to its whole four-point support.

The earlier nine-move bound for central maps at these quartic marks continues to hold after deletion. The construction disproves compulsory common external neighbors for all four native marks. It supplies many extenders for each native triple. Neither finite-field conclusion decides the general native-triple question for arbitrary linear four-systems or for real configurations.
