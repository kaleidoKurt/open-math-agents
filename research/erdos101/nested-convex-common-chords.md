# Common four-point chords of two nested polygons

Let \(A,B\) be finite sets of points in strict convex position in the real plane, with \(B\) in the interior of \(\operatorname{conv} A\). A common secant contains two points of each set. It contains exactly four points of \(A\cup B\), since no three vertices of either polygon are collinear. Write \(N=|A|+|B|\).

* For every fixed \(K\) there are arbitrarily large rational examples with \(B=A/2\) having at least \(N(\log N)^K\) common secants.
* For unrestricted nested polygons one can simultaneously impose \(|(A\cup B)\cap C|=O_D(\sqrt N)\) on every plane curve \(C\) of fixed degree \(D\).
* The endpoint-pair/center-pair relation for two successive common secants contains every complete bipartite graph \(K_{m,k}\), even for rational points. Its two parts are \(m\) disjoint outer endpoint pairs and \(k\) disjoint inner center pairs, with one outer intermediary per incidence. An upper bound which forbids a fixed \(K_{s,t}\) in this incidence graph requires additional geometry.
* A near-quadratic example with one fixed affine division ratio on its designated lines needs \(N^{1/2-o(1)}\) convex-position classes in every projective chart of the same plane.

These statements concern growing, subquadratic constructions or imposed ratios. The fixed-power estimate \(O(N^{2-\epsilon})\) for unrestricted nested polygons remains open here.

## 1. Many chords of polygons related by one fixed homothety

Let \(S\) be a finite set of positive integers containing \(1\), and put

\[
 A=\{(s,s^2):s\in S\}\cup\{D=(0,-1/4),F=(-1,2)\},
 \qquad B=A/2.
\]

Every parabola point is strictly exposed by its tangent \(y=2s x-s^2\), since all other vertices lie strictly above it. The two added points uniquely minimize the \(y\)- and \(x\)-coordinates, respectively. The origin has strictly positive barycentric coordinates \(6/7,1/14,1/14\) in the triangle \(D,F,(1,1)\). Scaling by \(1/2\) about the origin therefore puts all of \(B\) in the interior of \(\operatorname{conv} A\).

A line through the outer abscissae \(1,T\) has equation \(y=(1+T)x-T\). For its inner abscissae \(U,V\) on \(y=2x^2\) the two conditions are \(2(U+V)=1+T\) and \(2UV=T\). Choose

\[
 0<z<1/4,\quad U=1+z,\quad V=1+(2z)^{-1},\quad
 T=2UV=3+2z+z^{-1}.
\]

The four abscissae occur in the strict order \(1<U<V<T\). After the linear dilation \((x,y)\mapsto(gx,g^2y)\), the four required parameters of \(S\) become

\[
 g,\qquad gT,\qquad 2gU,\qquad 2gV .
\]

Different working pairs \((g,z)\) give different lines. The intersections with the outer parabola recover the smaller abscissa \(g\) and their ratio \(T\), which strictly decreases with \(z\) on this interval.

### Many distinct rational templates

Fix an integer \(u\ge2\). For a large integer \(y\) let \(X=y^u\). The number of \(y\)-smooth integers up to \(X\) is asymptotic to \(\rho(u)X\), with \(\rho(u)>0\). With \(a=\rho(u)/4\), at least \(c_uX\) smooth integers belong to \([aX,X]\) for large \(y\). Split this interval into full disjoint integer blocks of \(y\) consecutive terms, discarding at most \(2y\) leftovers. A positive fraction of these blocks must have smooth-number density at least \(c_u/2\), after decreasing \(c_u\) if necessary. Each such block has at least \(c'_u y^2\) positive-difference three-term arithmetic progressions of smooth numbers by Varnavides's theorem. In all there are at least \(c''_u Xy\) pairs \((q,p)\) for which \(q,q+p,q+2p\) are \(y\)-smooth, \(1\le p\le y\), \(aX\le q\le X\). [Hildebrand, *On the number of positive integers ≤ x and free of prime factors > y*](https://www.sciencedirect.com/science/article/pii/0022314X86900132) [Varnavides, *On Certain Sets of Positive Density*](https://doi.org/10.1112/jlms/s1-34.3.358)

There are at most \(Xy\sum_{g>G}g^{-2}\le Xy/G\) pairs with \(\gcd(p,q)>G\), since each such pair contributes to the summand for its gcd. Choose a sufficiently large constant \(G=G_u\). Each reduced fraction among the retained pairs can occur at most \(G\) times. Consequently there are \(\gg_u Xy\) different \(z=p/q\) in \((0,1/4)\) for large \(y\). Dividing numerator and denominator is optional when evaluating the three smooth ratios

\[
 T=\frac{(p+q)(q+2p)}{pq},\qquad
 2U=\frac{2(q+p)}q,\qquad
 2V=\frac{2p+q}{p}.
\]

All their numerator and denominator prime factors are \(\le y\), since \(p\le y\). Each numerator and denominator is at most \(9X^2\).

### One exponent box realizes a positive fraction of dilations for every template

Take \(L=\lceil24\log_2(9X^2)\rceil\) and

\[
 S=\left\{\prod_{\ell\le y,\ \ell\ {\rm prime}}\ell^{a_\ell}:
                  0\le a_\ell<L\right\}.
\]

For any of the three multipliers \(H=T,2U,2V\), the valuation vector satisfies \(\sum_\ell|\nu_\ell(H)|\le2\log_2(9X^2)\). For a uniformly chosen \(g\in S\), the probability that \(\nu_\ell(gH)\) exits its interval is at most \(|\nu_\ell(H)|/L\). The union bound over the primes and the three multipliers leaves at least \(3|S|/4\) good dilations for each template. Thus the number of common secants is \(\gg_u |S|y^{u+1}\). Since \(\log N=\pi(y)\log L+O(1)\ll_u y\log\log y\), choosing \(u>K+1\) yields the stated \(N(\log N)^K\) lower bound. By taking a sufficiently large example for each increasing integer \(K\), the exponent of the logarithm can tend to infinity along a single sequence. The constants in the template count depend on the chosen \(u\).

## 2. A version dispersed across fixed-degree curves

This variation preserves the same growth of common secants and gives rational nested polygons. Each block uses outer abscissae \(S\cup(S/2)\) on \(y=x^2\) and inner abscissae \(S/2\) on \(y=2x^2\). Adding the extra outer abscissae gives every inner point an outer vertex directly below. Write \(s_*=|S|\), let \(k=s_*\), and use \(k\) affine images of the same block. At index \(1\le i\le k\) use

\[
 (x,y)\longmapsto
 (i+\alpha x,\ i^2+2i\alpha x+c_i\alpha^2 y),\qquad
 \alpha=(100\max S)^{-1},\quad c_i=3+\frac1{i+1}.
\]

Add two outer vertices \((\pm(k+2),(k+2)^2)\). The \(2k\) carrier parabolas are given near the \(i\)th block by

\[
 f_{i,c}(i+u)=i^2+2iu+cu^2,\qquad c=c_i\text{ or }2c_i,\qquad 0<u\le1/100.
\]

Their leading quadratic coefficients are pairwise distinct. Every vertex of each class has its own strictly supporting tangent against the rest of that class. Within one block this is strict convexity of its parabola. For a point in another block \(j\), the vertical distance above the tangent to \(f_{i,c}\) at \(i+u\) is

\[
  (j-i)^2+2(j-i)v-2cu(j-i+v)+c'v^2+cu^2,
 \qquad 0\le v\le 1/100,\quad 0<c,c'\le7.
\]

It is positive because \(|j-i|\ge1\). The same test with \(v=0\) handles the two added vertices, which are themselves extreme by abscissa. Each inner point lies strictly above an outer vertex with identical abscissa and strictly below the horizontal chord joining the two added vertices. The relative interior of that chord lies on no other supporting line. Hence each inner point lies strictly inside the outer convex hull.

There are \(\asymp k s_*\) total points. Common secants from different blocks are distinct because each already contains both its outer vertices. In particular the number is \(\gg_u k s_* y^{u+1}\) and \(\log N=2\log s_*+O(1)\). For a nonzero plane polynomial of degree \(D\), at most \(\lfloor D/2\rfloor\) carrier parabolas divide it. They together support at most \(2s_*\lfloor D/2\rfloor\) vertices. The restriction to each other parabola is a nonzero univariate polynomial of degree at most \(2D\); these contribute at most \(4Dk\) further points, plus the two added vertices. This proves the uniform \(O_D(\sqrt N)\) bound. Homothety is asserted in Section 1. The block construction places both polygons by separate common affine maps in each block.

## 3. A complete bipartite graph of two-step common chords

An endpoint row is an ordered pair \((X,Z)\) of distinct outer vertices. A column is an ordered pair \((q,p)\) of distinct inner vertices. The row and column are incident when an outer intermediary \(Y\) satisfies \(q\in XY\) and \(p\in YZ\), and both these lines are genuine common secants. For every fixed \(m,k\ge1\) there are rational nested polygons containing \(m\) rows and \(k\) columns with all \(mk\) incidences. They use \(O(mk+m+k)\) vertices.

Parametrize the unit circle by \(P(t)=((1-t^2)/(1+t^2),2t/(1+t^2))\). On the initial circle, the line from \(P(t)\) through \(a_\lambda=((1-\lambda)/(1+\lambda),0)\), \(\lambda>0\), meets it again at \(P(-\lambda/t)\). This follows by substituting the two parameters in the line equation. Choose distinct rational \(w_1,\ldots,w_k\) in \((1,5/4)\) and \(\lambda_j=w_j^2\). For each \(j\), the successive centers \(a_{\lambda_j},a_{4\lambda_j}\) therefore send \(P(t)\) first to \(P(-\lambda_j/t)\) and then to \(P(4t)\).

Replace the centers by rational points on the upper half of a thin ellipse \(x^2+(y/\epsilon)^2=1\). For each \(w=w_j\) put

\[
 q_j=\left(\frac{1-w^2}{1+w^2},\frac{2\epsilon w}{1+w^2}\right),
 \qquad
 p_j=\left(\frac{1-4w^2}{1+4w^2},\frac{4\epsilon w}{1+4w^2}\right).
\]

For \(m\) distinct rational numbers \(t\) in a sufficiently short interval immediately to the right of \(1\), set \(X_t=P(t)\), \(Z_t=P(4t)\), and

\[
 Y_{j,t}=(q_jX_t)\cap(p_jZ_t).
\]

At \(\epsilon=0\) the two lines meet transversely at \(P(-\lambda_j/t)\) since the three circle points \(X_t,Y_{j,t},Z_t\) are distinct. Choose the interval sufficiently short so all \(k\) intermediate parameter intervals are mutually disjoint, and avoid any of the finitely many outer anchor parameters chosen below. At zero the full collection of outer vertices is therefore a finite collection of distinct circle points. Their strictly supporting inequalities persist for all sufficiently small positive rational \(\epsilon\), by continuity of each intersection.

For each spoke, add its second intersection with the inner ellipse to the inner vertex set, together with the original \(2k\) centers. This second intersection exists, is distinct and rational for small positive rational \(\epsilon\). More explicitly, for a spoke through \(c=(\xi,\epsilon h)\) directed by \(d\), the second intersection parameter from \(c\) is

\[
 -2\,\frac{\xi d_x+\epsilon^{-1} h d_y}
              {d_x^2+\epsilon^{-2}d_y^2}.
\]

Here \(h>0\) and \(d_y\) tends to a nonzero limit, since \(X_t,Z_t\) have nonzero ordinates. The parameter has size \(O(\epsilon)\) and is nonzero. Thus all inner vertices are on a single strictly convex ellipse and tend to points of the segment \([-3/4,0]\times\{0\}\): indeed \(w<5/4\) implies \((1-4w^2)/(1+4w^2)>-3/4\). Include a fixed finite set of rational circle anchors whose convex hull contains this segment in its interior, for instance the four coordinate axis points. Excise \(t=1\) and any finite anchor collisions when choosing samples. The inner vertices then lie strictly inside the outer hull for small enough \(\epsilon\). Along each spoke the two outer vertices and the two inner vertices are distinct. For \(\epsilon=0\) any coincident spokes from distinct centers would have to be the common horizontal axis, which they are not. At a fixed center the relevant circle endpoints are distinct and on a small common arc, so all its prescribed lines are distinct. These finite distinctions persist at positive \(\epsilon\). All asserted incidences now hold exactly. A representation with rational parameters and successively smaller rational \(\epsilon\) terminates after exact orientation and containment tests succeed.

Strict nesting guarantees radial order and sends each ray through a center to a unique boundary exit. The construction shows the flexibility that remains when comparing *products* of two such chord maps with distinct pairs of centers. In particular, pairwise bounded codegree for these columns cannot be deduced from monotonicity or strict convexity. When \(m\) and \(k\) are comparable the construction uses order \(mk\) points.

## 4. Obstruction to projectively recharting the fixed-ratio examples

For a strict convex-position set \(C\) and nonzero \(v\), at most two pairs in \(C\) have difference \(v\). If three did, their three parallel supporting segments of the same vector must lie on distinct parallel lines. The convex hull of the two outside segments cuts the middle line in a segment of vector \(v\) whose endpoints are proper convex combinations of outside points. The two middle vertices would have to be the endpoints of the full convex-hull section by that line. This section both contains the first segment and has the same length, contradicting extremality. Consequently the additive energy \(E(C)=\sum_w r_{C-C}(w)^2\) is at most \(3|C|^2\).

If \(T\) is covered by \(L\) strict convex-position classes, partition it into disjoint classes \(C_i\) within that cover. The identity \(\sum_w r_{C_i-C_j}(w)^2=\sum_w r_{C_i-C_i}(w)r_{C_j-C_j}(w)\), the triangle inequality in \(\ell^2\), and Cauchy–Schwarz give

\[
 \sqrt{E(T)}
 \le\sum_{i,j}(E(C_i)E(C_j))^{1/4}
 \le\sqrt3\,\left(\sum_i\sqrt{|C_i|}\right)^2
 \le\sqrt3\,L |T|.
\]

For a projectivity of the plane with finite images at the points involved, its image of a strict convex-position class can be covered by two such classes. Split by the sign of its homogeneous denominator. A convex combination of images on one sign side that contradicts extremality pulls back to a convex combination with positive reweighted coefficients, giving the corresponding contradiction in the original class. Apply this observation to the inverse projectivity when a transformed configuration has a given class cover.

For \(\lambda\ne0,1\), the count of triples \(z=(1-\lambda)x+\lambda y\) in \(T\) is at most \(\sqrt{|T| E(T)}\). In fact \(\sum_z r_{(1-\lambda)T+\lambda T}(z)^2\le E(T)\) by mixed-energy Cauchy–Schwarz and invariance of energy under nonzero scalings, followed by Cauchy–Schwarz on \(z\in T\). Thus if some projective chart of a planar \(N\)-point configuration has \(L\) strict convex-position classes, the number of triples at a fixed division ratio in the *original* chart is at most \(2\sqrt3 L N^{3/2}\). In particular the sphere-based construction with \(N^{2-o(1)}\) equally spaced designated four-point sections needs \(N^{1/2-o(1)}\) such classes in every chart of any faithful affine planar projection. This includes the familiar realization by generic affine projection and subsequent planar homographies. An arbitrary projective projection from the original higher-dimensional space has an additional denominator which need not factor through the same affine projection. The argument gives no general obstruction for that case. [Solymosi and Stojaković, *Many collinear k-tuples with no k+1 collinear points*](https://arxiv.org/abs/1107.0327)

## Finite checks

Run the adjacent file [check_nested_chords.py](check_nested_chords.py) with Python 3. All orientation, incidence, and support tests use integers or exact rational arithmetic. For the prime box on \(2,3,5\) of side six, the \(218+218\) vertices have exactly 355 common secants by exhaustive intersection of their secant-line sets, including 60 lines from the sampled templates. Three independently placed blocks have \(758+648\) vertices and 180 explicitly checked designated secants. The two-step construction realizes \(K_{8,5}\) with \(68+90\) vertices and all 80 distinct prescribed four-point spokes.
