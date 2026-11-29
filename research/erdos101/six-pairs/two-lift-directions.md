# Two lifted points suffice on a four-point line

Let \(X\) have at most \(n\) points in real affine three-space, with at most \(\nu\) on a line. Let \(D\) have at most \(Cn\) points in the real projective plane of directions, with at most \(\kappa\) on a projective line. For fixed \(C,\nu,\kappa\), the number of ordered pairs of distinct points of \(X\) whose difference has direction in \(D\) is

\[
          O_{C,\nu,\kappa}\!\left(n^2\exp[-c_{C,\nu,\kappa}(\log(2n))^{1/7}]\right).
\]

The edges may form a bipartite graph. This matters for Erdős 101 because each physical carrier needs consistent scalar lifts at **two** of its four marks. A third mark supplies only a projective direction, and the last mark may be arbitrary.

## One estimate for homothetic triangles

Put \(s=(\log(2n))^{1/7}\). In a set of at most \(C' n\) real points with fixed line cap, the number of ordered pairs of ordered noncollinear triangles related by a homothety \(x\mapsto ax+b\), \(a\ne0\), is \(O(n^4e^{-c_0s})\). This includes translations and the identity. A generic projection reduces the upper bound to the plane. The cited proof combines the rich-homothety incidence bound of Aiger and Sharir, the affine-group energy bound of Petridis, Roche-Newton, Rudnev and Warren, and a progression estimate for the additive energy of a set with bounded line occupancy. We use this triangle estimate independently of the hypotheses of Erdős 101. [Proof of the quantitative triangle estimate](direction-triangles.md) · [Aiger and Sharir](https://arxiv.org/abs/1709.02933) · [Petridis, Roche-Newton, Rudnev and Warren](https://arxiv.org/abs/1911.03401)

First fix any affine plane \(P\). Choose affine coordinates with \(P\) given by \(z=0\). Write the nonhorizontal directions in \(D\) as \((q,1)\), \(q\in\mathbb R^2\), and identify \(X\cap P\) with its planar coordinates. Their union has at most \((1+C)n\) points and line cap \(\nu+\kappa\). For each point \((v,h)\in X\) off \(P\), the neighbors in \(P\) are exactly the available images \(v-hq\). Different off-plane points give different homotheties. If such a map has \(m\) matches, with \(m>2(\kappa+2)\), its matched inputs give \(\gg m^3\) ordered noncollinear triangles. An ordered noncollinear triangle and its ordered image determine their homothety uniquely. The moment bound and Hölder therefore bound the total number of edges from off-plane points to \(P\) by \(O(n+n^{2/3}(n^4e^{-c_0s})^{1/3})\). Inside \(P\) only \(\kappa\) directions are available, each contributing at most \(\nu-1\) neighbors per point. Uniformly over \(P\), the number of ordered edges touching it is \(O(n^2e^{-c_1s})\) for some \(c_1>0\).

## Directions of pairs with many common neighbors

Choose \(Q=\exp(a s)\), with fixed \(a>0\) chosen sufficiently small below. Suppose there are at least \(n^2/Q\) ordered edges. Repeatedly discard a plane containing at least \(n/Q^5\) remaining points. At most \(Q^5\) deletions are possible. The preceding estimate leaves at least \(n^2/(2Q)\) edges for large \(n\) if \(6a<c_1\). Write \(Y\) for the remaining points and keep the original \(n\) as upper size parameter.

Call a pair of distinct points of \(Y\) popular if it has at least \(n/Q^4\) common neighbors. Fix a popular pair \(x,y\). At most \(\nu\) common neighbors are on \(xy\). Every other common neighbor \(z\) gives two distinct members \([z-x],[z-y]\) of \(D\), whose joining projective line contains \([y-x]\). A single such projective line accounts for at most \(\kappa(\nu-1)\) common neighbors, by the possible directions from \(x\) and the cap along each of these affine lines. Thus \([y-x]\) is on \(\gg n/Q^4\) distinct secants from a list of \(O(n^2)\) secants of \(D\). The dual Szemerédi–Trotter bound \(O(L^2/r^3+L/r)\) for points on at least \(r\) lines among \(L\) shows that the set \(D'\) of popular-pair directions has \(O(nQ^{12})\) elements. A generic choice of chart gives the same estimate for projective incidences. [Szemerédi and Trotter](https://doi.org/10.1007/BF02579194)

The sum of the cubes of vertex degrees is \(\gg n^4/Q^3\). Among the ordered triples of neighbors counted with a center, repeated vertices cost \(O(n^3)\). A triple with some unpopular pair costs at most \(3n^4/Q^4\) over all centers, by first choosing that pair and the third vertex. Divide the remaining count by the at most \(n\) choices of center. Removing \(O_\nu(n^2)\) collinear triples leaves \(\gg n^3/Q^3\) noncollinear ordered triangles all of whose sides have directions in \(D'\).

## Counting the shapes that these triangles can have

Let \(K=\lceil Q^5\rceil\). The Elekes–Tóth incidence theorem gives \(O(n^3/k^4+n^2/k^2)\) planes with at least \(k\) points of \(Y\), for \(k\ge K\) and \(n\) large. Each such plane is nondegenerate in their required sense because a line contains at most \(\nu\) of its points. Summing the cube of plane occupancy in dyadic ranges from \(K\) to \(n/Q^5\) bounds the number of triangles on these planes by \(O(n^3/K+n^3/Q^5)\). The two summands come from summing \(n^3/k\) and \(n^2k\), respectively. [Elekes and Tóth, *Incidences of not-too-degenerate hyperplanes*](https://doi.org/10.1145/1064092.1064098)

Every remaining triangle has fewer than \(K\) points of \(Y\) in its plane. For a given projective line of directions, the corresponding parallel planes partition \(Y\). Those with at most \(K\) points contain in total at most \(K^2n\) ordered triangles. Take \(J=\lceil Q^{22}\rceil\). There are \(O(|D'|^2/J^2)\) projective lines containing more than \(J\) members of \(D'\), by counting pairs. Discarding their remaining triangles costs \(O(n^3Q^{-10})\).

There are still \(\gg n^3/Q^3\) triangles. Their ordered triples of side directions have \(O(|D'|^2J)=O(n^2Q^{46})\) possibilities. The first two directions determine their projective line. Three ordered side directions of a noncollinear triangle determine its shape up to homothety, since the direction of the difference of two independent edge vectors determines their relative scale. Cauchy–Schwarz now gives \(\gg n^4/Q^{52}\) ordered pairs of homothetic triangles. Taking \(52a<c_0\) contradicts the moment bound for large \(n\). This proves the pair theorem.

## Application to the original marks

Fix homogeneous representatives \(\hat p=(p_x,p_y,1)\) of a planar cap-four set \(S\) and use an affine coordinate \(x\) separating the marks. For different \(p,q,d\) on one line, the difference \(w_q\hat q-w_p\hat p\) points in direction \([\hat d]\) exactly when

\[
                 w_p(x_p-x_d)=w_q(x_q-x_d).
\]

The coordinate equality also holds in the other planar coordinate by collinearity. It forces \(w_p\ne w_q\) for nonzero weights. Distinct physical marks always have distinct lifted vectors. If each physical mark has at most \(H\) available nonzero weights, the lifted set has at most \(Hn\) points and line cap \(4H\). The projectivization of an affine line lies on a projective line or consists of a single point. Use \(D=\{[\hat d]:d\in S\}\). It follows that at most \(O_H(n^2e^{-c_Hs})\) distinct physical carriers can choose just one successful pair \(p,q\) and one other direction mark \(d\). This conclusion applies even to three-point carriers. For a pool of total size \(Hn\) with no pointwise cap, the bound is still \(o_H(n^2)\). Discard carriers touching a mark with more than \(K_0\) eligible lifts at a cost of at most \(Hn^2/K_0\), then let \(K_0\) tend to infinity after the large-\(n\) limit.

In particular, for any cap-four configuration in real projective three-space and any projective plane \(P\), only \(O(n^2e^{-cs})\) distinct lines have two marks outside \(P\) and another in \(P\). Send \(P\) to infinity and apply the theorem. In a planar realization a line at infinity contains at most four marks, so this last bound alone leaves the original four-point count open.
