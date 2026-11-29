# A curve-free bound from homogeneous representatives

## A quantitative special case of Erdős 101

Let \(S\) be \(n\) points of the real projective plane with at most four on a line. A nonzero vector in \(\mathbb R^3\) **represents** its projective point. Take any collection of distinct lines, choose any three different marks on each, and allow different choices and orders on every line. Suppose a pool of \(m\) nonzero representatives supplies an equation \(u+v=w\) for those three marks on every selected line. Several vectors in the pool can represent the same point. The minimum possible pool size is invariant under projective transformations, since an invertible linear transformation preserves all the vector equations and distinct vectors.

* For any fixed \(C>0\), a pool of at most \(Cn\) representatives can cover fewer than \(n^2/(\log n)^{1/150}\) distinct lines for all sufficiently large \(n\) in terms of \(C\).
* For any fixed \(\delta>0\), covering at least \(\delta n^2\) distinct lines requires more than \(n(\log n)^{1/300}\) representatives for sufficiently large \(n\) in terms of \(\delta\).

Both estimates allow an unrestricted fourth point. In particular, fix an affine chart and \(h\) real division ratios different from 0 and 1. If a four-point line has three marks \(p,q,r\) with \(r=(1-t)p+tq\) for one of those ratios, then \((1-t)(p,1)+t(q,1)=(r,1)\). A single pool of at most \((2h+1)n\) representatives covers all such lines. The first bound thus proves the conjectured subquadratic count for this class, uniformly in the chosen chart and the numerical values of the ratios. They may change with \(n\). Taking \(t=1/2\) includes four-point lines containing a midpoint triple. A fixed number of different charts is also allowed by taking the union of their pools in a common homogeneous coordinate system. [Lean proof of the affine lift identity](ProjectiveLift.lean)

### Keeping enough rows after passing to additive structure

Let the number of chosen lines be at least \(\delta n^2\), put \(M=\max(m,n)\), and set \(k=\lceil4M^2/(\delta n^2)\rceil\). Choose one witnessing ordered triple of representatives per line. The resulting bipartite graph on two copies of the pool is simple. Two different lines cannot supply the same ordered pair of nonproportional representatives. All edge sums belong to a set of size at most \(M\). Pad to \(M\) vertices per side by isolated vertices.

Fox and Sudakov's graph theorem gives subsets \(U,V\) retaining \(e\gg M^2/k^2\) **original** edges, with \(\gg M^2/k^7\) three-edge paths between every cross-pair. Its size assumption \(2M\ge 2^{18}k^5\) holds for sufficiently large \(n\) in the two regimes below. No isolated padding vertex belongs to these nonempty parts. For fixed \(u,v\), a path \((u,b,a,v)\) writes \(u+v=(u+b)-(a+b)+(a+v)\). The first and third edge sums recover the path when the endpoints are fixed. Choosing one endpoint pair per distinct sum gives \(|U+V|\ll Mk^7\) from at most \(M^3\) ordered triples of sum labels. Also \(|U|,|V|\gg M/k^2\). [Fox and Sudakov, Theorem 3.1](https://arxiv.org/pdf/0706.1920#page=6)

Plünnecke's inequality with initial set \(V\) and summand \(U\) gives \(|U+U|\le |U+V|^2/|V|\), hence \(|U+U|\le K|U|\) for \(K=O(k^{18})\). Indeed the inequality supplies a nonempty \(V'\subset V\) with \(|V'+2U|\le (|V+U|/|V|)^2 |V'|\). Green and Ruzsa then put \(U\) inside a proper generalized arithmetic progression \(P\) of rank \(d\ll k^{72}\log(2k)\) and cardinality at most \(fM\), with \(\log f\ll k^{72}\log^2(2k)\). This use of Freiman's theorem is in the additive group of real vectors, where the finite subgroup in a coset progression is trivial. [Petridis, Theorem 1.1](https://arxiv.org/pdf/1101.3507#page=1) · [Green and Ruzsa, Theorem 1.1](https://arxiv.org/pdf/math/0505198#page=2)

### The projective count

Let \(L\) be the number of elements on the longest progression side, of direction \(v\). In either regime in the statements, \(|U|\to\infty\), so this direction is nonzero. Fix the other progression coordinates to partition \(P\) into \(|P|/L\) fibers. Every fiber lies on an affine line in \(\mathbb R^3\) parallel to \(v\). For a line \(a+\mathbb R v\) missing the origin, all its points project into the projective line \(\mathbb P(\operatorname{span}(a,v))\), so at most four different marks of \(S\) occur. All radial fibers, including any distinct parameter fibers on the same radial line, together contribute just the one possible point \([v]\). The zero vector is absent from \(U\). This gives
\[
       \#\{\hbox{physical row marks represented by }U\}
              \le 1+4|P|/L.
\]
Each physical point is the row of at most \(n\) of the original lines, as different lines through it cannot reuse another mark. This is where retaining original edges, rather than merely locating a large additive subset, enters. Thus
\[
       e/n\le 1+4fM/L.
\]
The projection onto a planar line and its four-mark bound are kernel-checked in the supplied Lean file, using the registered noncollinearity condition. [Lean proof](ProjectiveLift.lean)

Now \(e/n\gg M/k^2\), since \(M\ge n\). In the regimes below \(M/k^2\to\infty\), so \(L\ll k^2 f\). Since \(|U|\le |P|\le L^d\) and \(n\le M\ll k^2|U|\), this gives the necessary inequality
\[
             \log n \ll k^{144}\log^3(2k).
\]
All implied constants up to this point are absolute. If \(m\le Cn\) and \(\delta\ge(\log n)^{-1/150}\), then \(k\ll_C(\log n)^{1/150}\). If \(\delta\) is fixed and \(m\le n(\log n)^{1/300}\), then \(k\ll_\delta(\log n)^{1/150}\). In each case the right hand side is \(O((\log n)^{0.96}(\log\log n)^3)=o(\log n)\). Both claims follow. These exponents are convenient uniform choices.

## What four points would need to supply

Here is a sufficient statement for the **original** conjecture, independent of either registered curve hypothesis. For every fixed \(\delta>0\), if at least \(\delta n^2\) real lines have four marks, some \(\alpha(\delta)n^2\) distinct lines admit choices of three marks and witnesses in a common pool of at most \(C(\delta)n\) representatives. The preceding theorem contradicts this statement's premise for sufficiently large \(n\). Even a pool of at most \(n(\log n)^{1/300}\) would suffice for that subfamily.

For prescribed triples with disjoint roles there is an exact finite test for one representative per mark. In a chart containing the instance, write each prospective output as \(r=(1-t)p+tq\), where \(t\ne0,1\). If the representative of \(p\) is \(s_p(p,1)\), the necessary and sufficient equations are
\[
             s_p=(1-t)s_r,\qquad s_q=t s_r.
\]
On a multigraph of these marked vertices, give the arc from \(r\) to \(p\) gain \(1-t\), and from \(r\) to \(q\) gain \(t\), with reciprocal gains on reverse arcs. A nonzero simultaneous choice exists exactly when every closed walk has product one. Necessity follows by telescoping. For sufficiency, propagate an arbitrary nonzero root scale along a spanning tree in each component and test every other edge. This gives a coordinate-independent existence test even though the individual gains depend on the chart. With multiple representatives, one may split a point into several vertices, assign occurrences to copies, and test that finite graph. Every collinear triple can be represented alone. Controlling how many copies must serve the whole family is the missing step.

Three-point incidence alone cannot yield the sufficient bound, even over \(\mathbb R\). On the graph \(P_t=(t,t^3)\), take row parameters \(1,\ldots,h\), columns \(h+1,\ldots,2h\), and outputs \(k=-i-j\). These are \(4h-1\) distinct marks, with \(h^2\) distinct triple lines and at most three marks on any line. Collinearity follows by factoring \(x^3-\mathrm{slope}\,x-\mathrm{intercept}\), whose three roots sum to zero. All the row and column choices are recoverable from each line because the roles are disjoint. This configuration admits abstract additive labels for every triple and, by the theorem, no linear-sized pool of projective representatives for a positive-density subfamily. An upper bound on the pool for Erdős 101 must therefore exploit the recurring **fourth** marks.

The 21-point real example in the companion note gives a different finite check in which all eight lines really do have a fourth mark. With the prescribed roles, enumerating all 256 subfamilies gives exactly six feasible choices of size six and none of size seven or eight with one representative per mark. Its three common symbols and two distinct group-forced completions also obstruct embedding the entire eight-triple table in any group. These finite examples leave open the asymptotic four-mark extraction above. [Coordinates and reproducible checks](check_table_capture.py) · [Group-table cubic theorem](group-table-capture.md)

### Why a fixed affine chart cannot force repeated exact ratios

This obstruction holds for **any** finite collection of ordered triples on distinct carrier lines. Choose an initial affine chart and write \(r=(1-t)p+tq\). In a new chart defined by a linear functional \(\ell\) as denominator, normalize each original column vector \(\hat p=(p,1)\) to \(\hat p/\ell(\hat p)\). The new division ratio is \(t\,\ell(\hat q)/\ell(\hat r)\). For different carriers, equality of their two ratio functions would make the homogeneous quadratic forms
\[
       t_1\ell(\hat q_1)\ell(\hat r_2),\qquad
       t_2\ell(\hat q_2)\ell(\hat r_1)
\]
identical in the coefficients of \(\ell\). Unique factorization would then identify the unordered pairs of projective linear factors. One matching would make the carriers coincide, as \(q_1=q_2\) and \(r_1=r_2\). The other would identify \(q_1=r_1\), impossible. Hence a generic chart, avoiding finitely many poles and equality loci, makes **all** the prescribed ratios different. The argument also allows all orderings of all triples per carrier by avoiding the inter-carrier equalities simultaneously. Finding a special chart could still help. The homogeneous-pool condition permits more freedom than any one chart.

## A fourth-point test using only ordinary projective incidences

Fix a marked anchor \(o\) with representative \(w\). For a mark \(x\ne o\), every other mark \(p\) on \(ox\), different from \(o,x\), supplies a unique vector \(u\) representing \(x\) such that \(w+u\) represents \(p\). This follows by taking the representative of \(p\) with coefficient one on \(w\) in the basis given by \(w\) and any representative of \(x\). There are at most two choices of \(p\), hence at most \(2(n-1)\) vectors in the entire pool for the anchor.

Let \(L\) be a four-point line missing \(o\). Send \(L\) to infinity and use \(o\) as the affine origin. If \(o,p,r,q\) is a nondegenerate parallelogram of marks in this chart and the directions of \(op,oq,or\) are three marks \(x,y,z\) of \(L\), then their representatives from the preceding pool satisfy \(u_x+u_y=u_z\). To see this directly, scale a defining functional of \(L\) to take value one on \(w\). Then \(w+u_x,w+u_y,w+u_z\) are the affine representatives of \(p,q,r\) with value one. The parallelogram condition is exactly their affine vector-sum identity. Equivalently, all five triples \(opx,oqy,orz,pry,qrx\) are collinear. This is an incidence test that does not use a metric. The fourth mark on \(L\) can be arbitrary. Requiring it also to be the direction of \(pq\) yields the special case with both diagonal directions marked.

Apply the first bound with \(C=2\) separately at each anchor. In every set \(S\) as above, the total number of distinct pairs \((o,L)\) admitting this marked parallelogram is
\[
               < n^3/(\log n)^{1/150}
\]
for all sufficiently large \(n\). Consequently it would suffice for the original Erdős problem to force \(\gamma(\delta)n^3\) such pairs whenever there are \(\delta n^2\) four-point lines. This is a concrete missing incidence theorem, with all witnesses in \(S\), that uses the fourth mark through the shared carriers. A fixed positive fraction of lines only needs a fixed positive fraction of qualifying anchors on average.

Exact tests show why an additional argument is needed. On the earlier 117-point integer projection of two shells there are 84 four-point lines. Among their 9,492 external anchor-line pairs, 432 have at least three available spokes from the anchor to marks on the line, each with a possible additional point. **None** of these pairs closes the parallelogram. Both the homogeneous-vector equation and the five collinearity tests give the same result. An eight-point positive control, a projective image of a square with its four directions marked, passes at all four external anchors, including the additional diagonal-direction test. The 117-point computation addresses the sufficiency of three available spokes in a finite instance. The asserted cubic-density lower bound for arbitrarily large dense configurations remains open. [Exact inputs, both predicates, and checks](check_table_capture.py)

A smaller cyclic obstruction uses the three sides of the triangle with vertices \((0,0),(12,0),(0,12)\). Along each cyclically oriented side mark the two division points at \(t=1/3,1/4\), giving nine marks and three four-point sides. Choosing one of the two extra points as output on each side would require the ratios of the endpoint scales around the triangle to multiply to one. Every factor is either 2 or 3. None of the eight choices works. The fourth point on each side therefore gives a genuine extra choice, yet cannot by itself repair a cycle of representatives for these prescribed endpoints.

The seven-point parallelogram is now excluded on any two disjoint nonsingular real projective conics. The near-quadratic Solymosi–Stojaković constructions also avoid it. This gives a lower bound on how quickly any fixed-density forcing threshold must grow. [Proof and Lean verification](non-fano-conics.md)
