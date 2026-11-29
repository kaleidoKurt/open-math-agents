# A dense harmonic pattern of directions and its obstruction in the plane

For arbitrarily large \(n\) there is a set \(A\) of \(n\) directions in \(\mathbb{RP}^1\) supporting a family \(\mathcal H\) of at least \(\delta n^2\) distinct quadruples, for an absolute \(\delta>0\), with the following properties.

* All quadruples have the same harmonic projective type, and any pair of vertices belongs to at most one quadruple.
* In any affine coordinate on the projective line, for any fixed division ratio \(t\), at most \(O(n^{3/2})\) quadruples have **any ordered triple** with that affine ratio.
* If the elements of \(A\) are the projected directions of an \(n\)-point plane set with no five collinear, only \(o(n^2)\) of these quadruples can lift to collinear quadruples. This is uniform in the planar realization and in the projection.

The first two statements give a fixed-positive-density obstruction to recovering a common affine ratio from one pencil, even if its four-uniform incidence pattern is pairwise linear. The last statement explains what the additional planar data impose.

## An exact integer construction

Take integer vectors \(u,v\) in two disjoint fixed angular rectangles of side lengths comparable to \(H\) in the positive quadrant, with both coordinates between \(H\) and \(3H\). For instance use \([H,6H/5]\times[2H,11H/5]\) for \(u\) and the rectangle with coordinates exchanged for \(v\). Their directions are different. Keep pairs for which

\[
                       u,\quad v,\quad u+v,\quad u+2v
\]

are all primitive integral vectors. There are \(\gg H^4\) such pairs. To check this choose a sufficiently large fixed \(P\), take \(W\) to be the product of all primes at most \(P\), and impose \(u\equiv(1,0), v\equiv(0,1)\pmod W\). None of the four vectors is zero modulo any such prime. There are \(\gg_W H^4\) input pairs satisfying the congruences. For each prime \(p>P\), conditioned on these congruences, the probability that either coordinate of a given vector vanishes modulo \(p\) is at most \(1/p+O_W(1/H)\); the two coordinate choices are independent. For \(u+v\) and \(u+2v\) one may condition on \(v\) first and use the uniform residue estimate for \(u\). Summing the four squared probability bounds over \(P<p\le9H\) gives \(O(1/P)+O_W(\log H/H)\). A larger prime cannot divide both positive coordinates. Taking \(P\) sufficiently large followed by \(H\) sufficiently large leaves a positive fraction of the congruence-restricted pairs.

Let \(A\) consist of directions of primitive positive integer vectors in \([1,9H]^2\) and use the unique positive primitive vector \(w\) to label its direction \([w]\). Then \(|A|=n\asymp H^2\); the upper bound is immediate, and the preceding positive density of input pairs already gives the lower bound. Relative to the basis \(u,v\), the projective coordinates of the four directions are \(0,\infty,1,2\), a harmonic range. For any two distinct directions on a designated quadruple, knowledge of their roles determines \(u,v\) uniquely: their actual primitive vectors are known and any two of the four coefficient rows \((1,0),(0,1),(1,1),(1,2)\) are independent. Thus each pair of labels has bounded codegree, allowing the six pairs in any one quadruple and the finitely many orderings. Greedily select a quadruple and discard those sharing a pair. This loses only a bounded factor and gives the claimed pairwise-linear family.

## Testing all affine charts

An affine coordinate chart on \(\mathbb{RP}^1\) is specified up to affine coordinate changes by a nonzero linear form \(\ell\) on \(\mathbb R^2\): the finite representative of a direction is \(w/\ell(w)\). Fix any triple of roles \(i,j,k\). There are nonzero constants \(a,b\) depending only on these roles such that \(w_k=a w_i+b w_j\). If all three are in the chart, the affine division coefficient on \(w_j/\ell(w_j)\) is

\[
                       \frac{b\ell(w_j)}{a\ell(w_i)+b\ell(w_j)}.
\]

For a fixed \(t\ne0,1\), equality gives one nontrivial linear equation on \((\ell(u),\ell(v))\). For each \(u\), unless the equation involves only \(u\), the integer \(v\)'s lie on a straight line, with \(O(H)\) possibilities in the enclosing square by projection to a nonconstant coordinate. If the equation involves only \(u\), reverse the count. Hence there are \(O(H^3)=O(n^{3/2})\) qualifying pairs, uniformly in \(\ell,t\). The finitely many ordered triples only change the absolute constant. Ratios 0 and 1 are unavailable for distinct finite marks.

## An arbitrary vertex scaling gives a planar exclusion

Suppose a projective projection of distinct plane points to \(\mathbb{RP}^1\) assigns them these directions. After choosing homogeneous coordinates compatible with the rank-two linear projection, the point above \([w]\) has a unique homogeneous representative

\[
                            \widehat w=(w_1,w_2,f(w))
\]

with the positive primitive first two coordinates. These vertex-by-vertex scalings need not arise by dividing by one fixed affine chart denominator.

If the four plane points above a designated quadruple are collinear, their representatives lie in one two-dimensional vector plane. Projection to the first two coordinates is a linear isomorphism on that plane, since \(u,v\) are independent. Thus both addition identities lift exactly:

\[
 \widehat{u+v}=\widehat u+\widehat v,\qquad
 \widehat{u+2v}=\widehat u+2\widehat v .
\]

Let \(X=\{\widehat w:[w]\in A\}\subset\mathbb R^3\). A positive proportion of \(n^2\) successful quadruples gives \(\gg n^2\) distinct ordered pairs with sum in \(X\), hence \(E_+(X)\gg n^3\) by Cauchy–Schwarz. Every real affine line in \(\mathbb R^3\) contains at most four points of \(X\). A line through the origin meets just one of the selected projective rays, and any other line radially projects into one projective line of the original plane. By Balog–Szemerédi–Gowers and the torsion-free Freiman theorem, there would be a subset \(Y\subset X\) of size \(\gg n\) inside a proper generalized progression of bounded rank and size \(O(|Y|)\). A longest side of length \(L\) covers \(Y\) by \(O(|Y|/L)\) parallel lines, each with at most four of its points. This bounds \(L\), then the progression and \(n\), a contradiction. Thus only \(o(n^2)\) of the designated quadruples lift. The argument also applies to any family admitting a positive-density collection of these coherent addition identities after arbitrary vertex scalings. [Reiher–Schoen](https://arxiv.org/abs/2308.10245) · [Green–Ruzsa](https://arxiv.org/abs/math/0505198)
