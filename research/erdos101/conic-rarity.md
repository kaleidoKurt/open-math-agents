# Rich secant pencils of a real conic

Let \(X\) be a set of at most \(n\) points of a nonsingular real projective conic \(C\). For \(p\notin C\), let \(h_C(p)\) be the number of lines through \(p\) containing two distinct points of \(X\). A set of centers is *cap four* if each real projective line contains at most four of them. All estimates are uniform in the conic, its points and the centers.

**Theorem.** For every \(\epsilon>0\) there are \(\gamma>0\) and \(n_0\) such that, for \(n\ge n_0\), at most \(n^\epsilon\) members of any finite cap-four set of centers outside \(C\) satisfy \(h_C(p)\ge n^{1-\gamma}\). In particular, for every fixed \(\delta>0\), the number with \(h_C(p)\ge\delta n\) is \(n^{o(1)}\). There is no cardinality assumption on the set of centers. The cap is needed only on the centers.

## The projective transformations

Assume \(X\) has at least four points. A real projective coordinate change makes \(C\) the conic \(xz=y^2\), parametrized by \([1:t:t^2]\) and the point \(t=\infty\). The line through two distinct points of parameters \(s,t\) has equation \(stx-(s+t)y+z=0\), interpreted homogeneously at infinity. For \(p=[u:v:w]\notin C\), the transformation exchanging the two members of each secant through \(p\) is consequently

\[
 g_p(t)=\frac{vt-w}{ut-v},\qquad G_p=\begin{pmatrix}v&-w\\u&-v\end{pmatrix}.
\]

Its determinant is \(uw-v^2\ne0\). The map \(p\mapsto[G_p]\) is a projective linear isomorphism onto the plane of trace-zero matrices in \(\mathbb P M_2(\mathbb C)\), restricted here to real points. Consequently distinct centers give distinct maps in \(G=\operatorname{PGL}_2(\mathbb C)\). The number \(b_p=|X\cap g_pX|\) is at least \(2h_C(p)\). A pair of distinct chord endpoints contributes twice, and tangent fixed points can only increase \(b_p\).

## Rich maps and abelian cosets

Suppose \(m>0\) transformations in \(A=\{g_p:p\in P\}\) each have \(b_p\ge \alpha n\ge4\), with \(0<\alpha\le1\). Here \(P\) may be any finite cap-four set satisfying this condition. Let \(Y\) be the ordered triples of pairwise distinct parameters in \(X\). The action of \(G\) on ordered triples of distinct points of \(\mathbb P^1(\mathbb C)\) is free. Writing \((s)_3=s(s-1)(s-2)\), we have

\[
 |Y|\le n^3,\qquad |Y\cap g_pY|=(b_p)_3\ge (\alpha/2)^3|Y|.
\]

Put \(\beta=(\alpha/2)^3\). For each fixed integer \(J\ge1\) define

\[
 L=\beta^{-2^J}(|Y|/m)^{1/J}.
\]

Murphy's free-action theorem gives a \(K\)-approximate group \(S\subset G\) with \(K\ll_J L^{C_0}\) and some \(g\in G\) with \(|A\cap gS|\gg_J L^{-C_0}m\). The exponent \(C_0\) is absolute. A finite symmetric set containing the identity is a \(K\)-approximate group here if its square is covered by \(K\) of its left translates. The proof of the free-action theorem uses the absolute exponent in Theorem 24. We use each \(J\) as a fixed integer. Also \(L\ge1\), since freeness yields \(m\beta|Y|\le |Y|^2\) by counting ordered pairs of elements of \(Y\). [Murphy, *Group Action Combinatorics*, Theorems 24 and 28](https://arxiv.org/pdf/1907.13569#page=22)

Lift \(S\) to its full preimage in \(\operatorname{SL}_2(\mathbb C)\) under the surjection with kernel \(\{I,-I\}\). This preimage is a finite \(2K\)-approximate group, by taking both lifts of each covering multiplier. The complex rank-one approximate-group theorem covers it by \(O(K^{C_1})\) left cosets of an abelian matrix subgroup, for an absolute \(C_1\). Indeed the theorem gives control by a commuting approximate group, whose generated subgroup is abelian. Project the covering back to \(G\) and translate it by \(g\). [Breuillard, Green and Tao, *Approximate Subgroups of Linear Groups*, Theorem 2.1(i), attributed there to Helfgott](https://arxiv.org/pdf/1005.1881#page=3)

Each covering coset contains at most four maps from \(A\). To see this, take a nonscalar \(H\) in the abelian matrix subgroup. Its matrix centralizer is the two-dimensional vector space \(\langle I,H\rangle\). Indeed there is a vector \(v\) for which \(v,Hv\) are independent. A map commuting with \(H\) is determined by its value on \(v\), and \(I,H\) are two independent commuting maps. Therefore every translate of the subgroup projects into a projective line in \(\mathbb P M_2(\mathbb C)\). A scalar-only subgroup projects to one point. A complex projective line containing two distinct real center images has a real line as its real locus, whose inverse image under \(p\mapsto[G_p]\) contains at most four centers. This argument uses the commuting lifts supplied by the theorem.

Combining the covering and proportion estimates gives absolute \(D>0\) and, for each fixed \(J\), a constant \(c_J>0\) such that

\[
 m\le c_J L^{D}\le c_J(2/\alpha)^{3D2^J}n^{3D/J}.
\]

Given \(\epsilon>0\), first choose \(J\) with \(3D/J<\epsilon/3\), then choose \(0<\gamma<1\) with \(3D2^J\gamma<\epsilon/3\). Substitution of \(\alpha=n^{-\gamma}\) gives \(m\le n^\epsilon\) for sufficiently large \(n\). For fixed \(\delta>0\), eventually \(\delta n\ge n^{1-\gamma}\). The same estimate holds if two subsets of the same conic supply the two endpoints, by passing to their union.

## Four-point lines on two conics with outliers

Let \(T\) be any cap-four real projective set of size \(n\). Join two different vertices when their line contains four members of \(T\), and write \(d(p)\) for the resulting degree. Take two nonsingular real conics \(C_1,C_2\), possibly coincident, and put \(u=|T\setminus(C_1\cup C_2)|\). For each \(j\) use \(X_j=T\cap C_j\) to define the chord count. At every \(p\in T\),

\[
 d(p)\le 3u+3\sum_{j:p\notin C_j}h_{C_j}(p).
\]

There are at most \(u\) four-point lines through \(p\) which contain another point outside the union, since different lines through \(p\) have disjoint sets of other points. On each remaining line, three different points other than \(p\) belong to the two conics. Two belong to the same conic \(C_j\). This conic cannot contain \(p\), since the restriction of its defining quadratic to the line has at most two zeros. Each four-point line contributes exactly three neighbors.

For every \(\epsilon>0\) there is \(\eta>0\) such that at most \(n^\epsilon\) vertices have \(d(p)>3u+n^{1-\eta}\), for all sufficiently large \(n\). Apply the single-conic theorem with exponent \(\epsilon/2\) to each conic, then decrease its richness exponent from \(\gamma\) to \(\eta=\gamma/2\) to absorb the factor six. In particular, if \(u=o(n)\), the number of vertices of degree \(\delta n\) or more is \(n^{o(1)}\) for each fixed \(\delta>0\). The number of unordered endpoint pairs with at least \(\delta n\) common neighbors is also \(n^{o(1)}\), since both endpoints must be among those vertices. All four-point lines, including lines meeting both conics, are included.

A reducible degree-two curve has at most eight points of a cap-four set on its real locus, since it is a union of at most two real lines or has at most one real point. Such a component may be counted among the outliers at a cost of at most eight. A nonsingular conic with empty real locus has no effect. For three conics a line can contain one additional point on each of the three. The two-conic argument uses the repetition among the three other vertices and so does not cover that distribution.

The qualitative exclusion of positive-density two-point conic secants in the original four-point problem is in Elekes and Szabó's Theorem 5.2. Their Theorem 5.2 gives a linear-size collinear subset under a quadratic incidence hypothesis. The result above concerns the asymmetric count of individual centers and pairs, including polynomially vanishing density. [Elekes and Szabó, *On Triple Lines and Cubic Curves*, Theorem 5.2](https://doi.org/10.1007/s00454-023-00556-3)
