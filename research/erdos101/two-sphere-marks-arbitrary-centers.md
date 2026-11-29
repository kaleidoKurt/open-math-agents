# Two marks on a sphere with arbitrary external points

Let \(X\) be at most \(n\) points on one real sphere and let \(P\) be at most \(n\) points off it. The number of **distinct** lines with at least two members of \(X\) and at least two members of \(P\) is \(O_d(n^{2-\eta_d})\) in each fixed dimension \(d\), for some \(\eta_d>0\). There is no bound on the maximum number of collinear external points. The count is uniformly \(o(n^2)\) in arbitrary dimension. The same assertions hold for an ellipsoid. With the cap-four hypothesis on the entire configuration, they also hold for a projective cone with one vertex over an ellipsoid. All statements below are written arguments.

## Concentrating the external centers on lines

Let \(K\) be the largest number of points of \(P\) on a line. The proof of the [sphere secant estimate](two-spheres-reflections.md) gives, for fixed \(d,J\), the following bound on the number \(m\) of centers each lying on at least \(\alpha n\) proper secants of \(X\):
\[
 m\le C_{d,J}(K+d+1)\alpha^{-C_{d,J}}n^{C_d/J}.
\]
This holds whenever \(\alpha n\) is sufficiently large. The exponent \(C_d\) is independent of \(J\). In that proof the bound four on the centers appears only in the abelian-coset count. A coset of pairwise orthogonal normals has at most \(d+1\) members. In the other case all its centers lie on a single line, giving at most \(K\). Summing over the same bounded list of terminal flats yields the displayed inequality.

For each \(\phi>0\) there is \(\kappa>0\) such that if at least \(n^{2-\kappa}\) distinct secants meet \(P\), then \(P\) has a line with at least \(n^{1-\phi}\) points, for sufficiently large \(n\). Indeed, centers with fewer than \(n^{1-2\kappa}\) secants contribute at most \(n^{2-2\kappa}\) incidences. Each other center has at most \(n\) secants. There must be at least \(\tfrac12 n^{1-\kappa}\) such centers. Take \(\alpha=n^{-2\kappa}\) in the displayed inequality. First choose \(J\) with \(C_d/J<\phi/4\), then choose \(\kappa\) with \((2C_{d,J}+1)\kappa<\phi/4\), and absorb the fixed constant.

Remove all points on one such line from the remaining set of centers as long as at least \(n^{2-\kappa}\) distinct secants meet that remainder. At most \(n^\phi\) lines are recorded. At the end at most \(n^{2-\kappa}\) of the qualifying lines meet the remainder. Apart from the recorded lines themselves, every other qualifying line contains distinct external points on two distinct recorded lines. Their assignment to the recorded lines may be made disjointly.

## Two recorded lines

If the two recorded lines intersect projectively, they span a plane. A qualifying chord through their two assigned external points lies in that plane. The intersection of the sphere with it is a real conic, a point, or empty. Only the nondegenerate conic can supply two distinct marks. That conic and the two lines form a curve of degree four containing just two line components. Elekes and Szabó's Theorem 4.3 therefore bounds the number of qualifying lines for this pair by \(O(n^{2-\sigma})\) for an absolute \(\sigma>0\). A generic projective chart contains the finite sets if needed. [Elekes and Szabó, Theorem 4.3](https://doi.org/10.1007/s00454-023-00556-3)

If the recorded lines are skew, at most \(n\) qualifying chords meet both of them. They lie in their projective three-dimensional span. Each marked sphere point on a qualifying chord lies off both recorded lines, since it differs from the assigned external points. Through a point off two skew lines there is at most one line meeting both. In the four-dimensional vector span, decompose its representative into the unique sum of vectors in the two complementary two-dimensional subspaces. The resulting two projective directions are the only possible intersections.

Choose \(0<2\phi<\sigma\) with \(\sigma\le1\). Summing over at most \(n^{2\phi}\) pairs of recorded lines proves the fixed-dimensional bound after including the discarded terms.

## Dimension and cones

If the two-mark count exceeds \(c n^2\), choose two sphere marks and two distinct external marks on each of those lines. Different chosen four-sets share at most one point. Remove vertices of degree below \(cn/2\), and discard every four-set incident to the removed vertex. At least \(cn^2/2\) four-sets survive, and every remaining vertex sees at least \(3cn/2\) distinct other vertices on lines with a third remaining vertex. The total cardinality is at most \(2n\). The fractional Sylvester–Gallai theorem bounds the real affine dimension of the remaining vertices by \(O(1/c)\). Its affine span cuts the sphere in a sphere of that dimension or lower, a point, or the empty set. The last two cases cannot retain two distinct sphere points on a line. The fixed-dimensional result rules out \(cn^2/2\) surviving lines for large \(n\). This proves the uniform claim without imposing a line cap. An affine change of coordinates gives the ellipsoid version. [Dvir, Saraf and Wigderson, Theorem 1.9](https://arxiv.org/pdf/1211.0330#page=4)

For a cone over an ellipsoid with one projective vertex, project from the vertex into a complementary projective hyperplane. Each nongenerating four-point line meeting the cone twice maps injectively to a line having two base-ellipsoid marks and two external marks. Under the cap-four assumption, every projected chord between two specified base marks has at most sixteen originating lines, by its two fibers. At most \(O(n)\) generating lines carry four points. Choose a timelike hyperplane chart for the base ellipsoid with all projected points finite. The preceding dimension-uniform ellipsoid bound applies directly to the two sets of projected points, even though the projection can create arbitrarily long lines of external points. This gives a uniform \(o(n^2)\) estimate for the cones, and the fixed-dimensional power saving as well.

These arguments strengthen the singular-cone part of [the three-dimensional quadric result](quadrics-in-three-space.md). They also apply to a union of any three such marked carriers under cap four, by assigning each point to one carrier and counting repeated colors.
