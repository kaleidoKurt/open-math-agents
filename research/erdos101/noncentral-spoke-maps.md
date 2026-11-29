# Projectivities that align many rays through one point

Let \(A,B\) be finite sets of at most \(n\) points each in the real projective plane, and suppose each line contains at most four members of \(B\). For a center \(p\), count an input \(x\in A\) for a projectivity \(g\) when \(y=gx\in B\) and \(p,x,y\) are three distinct collinear points. Call this number \(m(p,g)\). In this note a projectivity preserves the pencil at \(p\) when it maps every line through \(p\) to itself.

For \(t>8\) and \(t^2\ge8n\), at most \(16n^2/t^2\) pairs \((p,g)\) have \(m(p,g)\ge t\) with \(g\) failing to preserve the pencil at \(p\). The centers may lie anywhere in the projective plane. In particular at a fixed threshold \(t=\delta n\) the bound is a constant. If \(P\) is any set of at most \(n\) possible centers and \(M(p)\) is the largest such match count at \(p\), then
\[
                         \sum_{p\in P}M(p)=O(n^{3/2}).
\]

## The conic determined by a center and a map

Represent \(p\) by a column \(P_0\ne0\) and \(g\) by an invertible matrix \(G\). Every counted source lies on the quadratic locus \(C\) with equation
\[
                         \det(P_0,X,GX)=0 .
\]
This polynomial vanishes identically precisely when \(g\) preserves the pencil at \(p\). Indeed, on every two-dimensional vector subspace containing \(P_0\), the vectors independent of \(P_0\) must map into the same subspace. They span it. Conversely preserving every such subspace gives the identity in \(X\). Hence in the cases counted here \(C\) is a proper conic. Both \(C\) and \(D=gC\) contain \(p\), by substituting \(P_0\) and \(G^{-1}P_0\).

If \(C\) were reducible over the complex numbers then \(D\) would be a union of at most two complex lines. Each contains at most four marked real outputs, since two distinct real points determine a real line. At least nine matches therefore imply that \(C,D\) are nonsingular irreducible conics. They are distinct. If they coincided, the three distinct collinear points \(p,x,gx\) would lie on the same nonsingular conic.

For fixed \(C,D,p\) there is at most one such \(g\). For a generic real point \(x\in C\), the point \(gx\) must be the second intersection of \(px\) with \(D\), since \(gx=p\) holds for at most one input. A nonsingular real conic containing \(p\) is parametrized by lines through \(p\), giving infinitely many eligible real inputs. Four generic points of \(C\) have no three collinear, and their images determine a plane projectivity. This also proves uniqueness when the counted finite sets of input points for two candidate maps are disjoint.

## Packing rich conics

If \(m\) distinct nonsingular conics each contain at least \(t\) marks of an \(n\)-point set, select exactly \(t\) marks per conic. Two distinct conics have at most four common points by Bézout's theorem. Write \(d_z\) for the number of selections containing \(z\). Cauchy–Schwarz gives
\[
             (mt)^2\le n\sum_z d_z^2\le n\big(mt+4m(m-1)\big).
\]
For \(t^2\ge8n\) this implies \(mt\le2n\). Finiteness follows already from five points determining a nonsingular conic. Apply the bound separately to the input and output sets. Each ordered choice of \(C,D\) gives at most four centers by Bézout, and hence at most four pairs \((p,g)\). This proves the stated tail bound. Summing the trivial bound \(|P|\le n\) below \(t_0=\max(9,\lceil\sqrt{8n}\rceil)\) and \(16n^2/t^2\) above \(t_0\) gives the claimed sum of the maxima.

For a single cap-four real set this supplements the bound for projectivities preserving the pencil. For each fixed \(\delta>0\), only \(O_\delta(n^{1-c_\delta})\) marked centers can have a projectivity of either kind moving \(\delta n\) marks along lines through that center. Combined with the deletion estimate, a counterexample to Erdős 101 would have a sequence of fixed positive four-line density in which every marked center and every projectivity move only \(o(n)\) marks along those lines, uniformly over centers and maps. The central-projectivity estimate is a written proof and the deletion implication is verified in Lean. [Pencil-preserving case](rich_projective_centers.md) · [Deletion and the exact original statement](ProjectivePruning.lean)

For one capped set of marks, Lean proves the full geometric result from actual nonsingular real matrices at marked centers. Five-point interpolation proves the intersection bound, and the determinant equations produce both conics. With \(t\ge9\) and \(8n\le t^2\), the number of marked centers is at most \(8n^2/t^2\). For every integer \(K\ge8\) with \(8n\le K^2\), the sum of their maximum match counts is at most \(2nK\). The written argument above also covers different input and output sets and counts pairs of centers and matrices. [Matrix theorem](PencilMatches.lean) · [Five-point interpolation](RealConics.lean) · [Finite packing and tail sum](ConicPacking.lean)

## Five or more four-point spokes

In an \(n\)-point cap-four set take a marked center and \(k\) distinct four-point lines through it. Count the star if one projectivity can move a mark into another mark on each chosen line, with both marks distinct from the center. For maps failing to preserve the center's pencil the total count is \(O(n^{11/2})\) at \(k=5\), and \(O_k(n^k)\) for each \(k\ge6\).

A source on a specified spoke has at most two possible targets. Four source points with no three collinear and their four images determine at most one projectivity. For a fixed center there are \(O(n^4)\) directed choices of this frame. Once the map is determined, at most \(m(p,g)^{k-4}\) extensions are possible up to a factor depending on \(k\). A collection of at least five distinct sources containing no projective frame must contain four collinear sources and at most one other source. Indeed, choose a line with three sources on it. If there are two outside the line, their join cuts it at one point, and two of the three on it avoid that point. The four form a frame. When \(k=5\) the collections without a frame therefore contribute \(O(n^3)\) possible source sets per center, using two points to specify the line and one point outside it. When \(k\ge6\) the cap ensures every source set contains a frame.

The maps with \(m(p,g)\le t_0\) contribute \(O_k(n^5t_0^{k-4})\) over all centers, in addition to the frame-free count. For larger \(m(p,g)\), split into intervals \([t,2t)\) by successive doubling from \(t_0\). The bound on pairs gives \(O_k(n^2t^{k-2})\) stars in each interval. The sum is \(O_k(n^k)\). Together these estimates give the claimed powers.

For \(k=5\) one can also obtain \(O(n^{75/14})\) using the real point-curve incidence theorem of Pach and Sharir. A family of \(m\) distinct nonsingular conics has \(O(n^{5/9}m^{8/9}+n+m)\) incidences with \(n\) points. Five points determine at most one nonsingular conic, two such conics meet at most four times, and a chart can contain every marked point. Thus at thresholds \(t\) exceeding a fixed absolute constant there are \(O(n^5/t^9+n/t)\) conics with \(t\) marks. The number of eligible pairs \((p,g)\) with \(m(p,g)\ge t>8\) is bounded by the square of this estimate times four. It is also \(O(n^5/t^4)\) by counting ordered frames of source moves: all matched sources of such a pair lie on a nonsingular conic. In dyadic intervals up to \(t=n^{5/14}\), the latter estimate bounds the total five-star count by \(O(n^5 n^{5/14})\). Above it, the former gives \(O(n^{10}/t^{13}+n^2t^3)\) in each interval. Summation gives the same bound. Below the fixed absolute threshold use the direct frame count. [Pach and Sharir, On the Number of Incidences Between Points and Curves](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/on-the-number-of-incidences-between-points-and-curves/D82C6E430EE5402A3FE18C724A0C14B1)

The exponent \(k\) is attained for every fixed \(k\ge6\). For example, take \(p=[1:1:1]\) and \(G=\operatorname{diag}(1,2,3)\). The contact conic is \(YZ-2XZ+XY=0\), which is nonsingular. Select \(m\) rational points \(x_i\) on it on different lines through \(p\), take each \(y_i=gx_i\), and put a fourth rational point \(z_i\) on \(px_i\). They can be chosen so that the only lines with three or more marks are the prescribed spokes. Inductively exclude the old pair-lines for \(x_i\) and \(gx_i\), exclude the lines from \(p\) to any old point, and omit the eigenpoints and \(g^{-1}p\). Each restriction omits finitely many points of the nonsingular conic. Then choose \(z_i\) off all old pair-lines and distinct from the three points already on its spoke. Any line containing two of the three new marks is that spoke. This produces \(3m+1\) rational points with \(\binom{m}{k}\) compatible stars at \(p\). Its number of four-point lines is \(m\).

Erdős 101 allows the pairs chosen on different spokes to have unrelated transformations. A positive-density implication that forces a fixed positive fraction of compatible five-spoke stars over the reals would settle the original conjecture, by combining the preceding bound and the little-\(o(n^6)\) bound for the pencil-preserving case. The fixed-density implication is the remaining question.
