# A seven-point obstruction on two disjoint real conics

**Theorem.** Two disjoint nonsingular real projective conics cannot contain the four vertices of a nondegenerate parallelogram, both side directions, and the direction of a diagonal. Here “parallelogram” refers to an affine chart in which the line carrying the three direction marks is at infinity. These seven points form the non-Fano configuration. The theorem holds for every such chart and uses just three marks on the direction line.

As a consequence, for arbitrarily large \(n\) there are \(n\)-point sets in the real plane, with at most four points per line and at least \(n^2\exp(-C\sqrt{\log n})\) four-point lines, that contain **zero** copies of the seven-point configuration. We use the construction of Solymosi and Stojaković for the point sets and lower bound. The exclusion follows from the next argument. [Solymosi and Stojaković, proof for even \(k\)](https://arxiv.org/pdf/1107.0327#page=6)

## Proof

Write \([v]\) for the projective point represented by a nonzero vector \(v\). Choose the origin of the parallelogram as \([W]\), and normalize representatives \(X,Y\) of its two side directions so that the adjacent vertices are \([X+W]\) and \([Y+W]\). In the chart where their direction line is at infinity, the fourth vertex is \([X+Y+W]\) and the diagonal direction is \([X+Y]\). The three vectors \(X,Y,W\) are independent. Label the seven marks
\[
 x=[X],\ y=[Y],\ z=[X+Y],\quad
 o=[W],\ p=[X+W],\ q=[Y+W],\ r=[X+Y+W].
\]
The six triples \(xyz,xop,yoq,zor,pyr,qxr\) are collinear.

Color the marks by which conic contains them. All six triples have both colors because a line meets a nonsingular conic in at most two points. Adjoin the **abstract** triple \(zpq\). The seven triples now use every pair of points exactly once. If every triple had both colors, each would contain exactly one same-color pair, giving seven such pairs. Any two-coloring of seven points has at least \(\binom32+\binom42=9\) same-color pairs. Thus \(z,p,q\) are all on one conic.

Let \(F\) be a homogeneous quadratic defining that conic. Choose its sign so \(F\) is positive on the other conic. This is possible since the real locus of a nonempty nonsingular conic is connected and is disjoint from the zero set of \(F\). More explicitly, the sign of \(F(v)/\|v\|^2\) is well defined on projective points. The usual rational parametrization identifies a nonsingular conic with a real point with the projective line over \(\mathbb R\), which is connected.

Every homogeneous quadratic satisfies
\[
 F(X)+F(Y)+F(W)+F(X+Y+W)
     =F(X+Y)+F(X+W)+F(Y+W).
\]
Expand its symmetric bilinear form to verify the identity. The three terms on the right vanish at \(z,p,q\). All four terms on the left are nonnegative. At least one of \(x,y\) belongs to the other conic since \(x,y,z\) are distinct collinear points. Its term is strictly positive. This contradiction proves the theorem.

The argument uses only that each color class has at most two marks on each line and that either class has a quadratic vanishing on it with a strict fixed sign on the other class. Lean verifies the finite coloring, the passage from a conic with no line component to the three-point test, and the contradiction for any two forms having these properties on the seven frame points. The external geometric facts here are the projective normalization and the sign choice for disjoint conics. [Lean source](NonFanoConics.lean)

## Why the near-quadratic examples avoid the configuration

For \(k=4\), the Solymosi–Stojaković construction starts with a finite subset of two concentric spheres in a high-dimensional Euclidean space. Its generic affine projection preserves and reflects collinearity for all triples of this finite set. This follows either from their construction or by choosing a projection avoiding each of the finitely many degeneracies of originally noncollinear triples. [Construction and projection](https://arxiv.org/pdf/1107.0327#page=4)

Suppose a marked parallelogram appeared in the plane. The preimages of \(o,p,q\) span an affine plane because their images are noncollinear. The preimages of \(x,y\) are in that plane by \(xop,yoq\), the preimage of \(z\) by \(xyz\), and the preimage of \(r\) by \(qxr\). The projection restricted to the plane is an affine isomorphism onto its image. The two concentric spheres cut this plane in concentric circles, points, or empty sets, since their centers project orthogonally to the same point in the plane. A point or empty section cannot support its color here. Indeed all six triples are bichromatic and no single vertex belongs to all six. Both sections must therefore be nondegenerate circles with distinct radii. The preceding theorem now excludes the configuration. In particular this conclusion does not assume that the whole projected \(n\)-point set lies on a plane curve.

## Consequence for the missing inverse theorem

Our direct line-count bound would settle Erdős 101 if \(\delta n^2\) four-point lines forced \(\gamma(\delta)n^3\) external anchor-line pairs with this marked parallelogram. The examples above show that even forcing **one** copy cannot use a threshold \(n^{2-\eta}\) for any fixed \(\eta>0\). They also exclude a threshold \(N(\delta)\) polynomial in \(1/\delta\) in a fixed-density forcing theorem. Indeed, along the constructed sizes take \(\delta_n=\exp(-C\sqrt{\log n})\). Any such threshold must exceed \(n=\exp((\log(1/\delta_n))^2/C^2)\) there. The fixed-positive-density question, and hence the original conjecture, remains open. [Direct line-count bound and the exact incidence criterion](projective-lift-bypass.md)

Density and uniqueness of the line through a pair also fail to force this figure in abstract incidence systems. Choose four-subsets of an \(n\)-point set independently with probability \(a/n^2\). For a fixed small \(a>0\) the expected block count is \((a/24+o(1))n^2\), while the expected number of pairs of blocks sharing at least two points is \(O(a^2n^2)\). A copy of the six triples on six distinct four-point carriers uses at most \(7+6=13\) vertices in their union. There are \(O(n^{13}(a/n^2)^6)=O_a(n)\) expected copies, including all choices of the additional point on each carrier. Delete a block from each collision and each forbidden copy. Some outcome has \(\Omega(n^2)\) surviving blocks by expectation. Declare every uncovered pair an ordinary two-point line. This yields a linear abstract incidence system of fixed positive density avoiding the figure. The remaining forcing question specifically concerns real projective realizations.
