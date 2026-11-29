# Heavy four-line pairs with few matches from every projectivity

There are absolute constants \(c,C>0\), an absolute positive integer \(q_0\), and arbitrarily large finite rational planar sets \(T\), of size \(n\), with at most four points on every line and the following two properties.

1. At least \(\exp(c\log n/\log\log n)\) distinct four-point lines have designated outer endpoints with at least \(n/q_0\) common four-line neighbors in a single root set. The full four-point traces of these lines lie in one set radial from every root. Here radial means that distinct members lie on distinct lines through the root.
2. Every nonidentity projectivity of \(\mathbb{RP}^2\) takes at most
   \[
                         C(\log n/\log\log n)^{1/3}
   \]
   points of \(T\) into \(T\), including fixed points. For a projectivity preserving each line through a marked center, the successfully moved source points all lie in a single projective two-plane before projection.

Thus both endpoints of every designated pair fail the \(\delta n\) projective-motion test simultaneously for every fixed \(\delta>0\) and sufficiently large \(n\). For each constructed size, first fix a rational realization in which every designated endpoint admits two homotheties each moving a fixed positive fraction of all marks. A rational realization satisfying properties 1 and 2 can be chosen arbitrarily close to this fixed one. Both have the same labeled signed planar order type and exactly the same ordered cross-ratios on every four-point line.

## A generic projection lemma

Let \(S\subset \mathbb P(V)\) be finite for a real vector space \(V\) of finite dimension at least four. Choose one nonzero vector for each point. Put
\[
             M_2(S)=\max_{\dim E=3}|S\cap\mathbb P(E)|.
\]
A nonempty Zariski-open set of linear maps \(\pi:V\to\mathbb R^3\) has the following properties. The induced projective map is defined and injective on \(S\), preserves collinearity and noncollinearity of all triples, and, at every center \([\pi P]\) with \([P]\in S\), the set of source points successfully moved by **any single** pencil-preserving projectivity lies in a projective two-plane upstairs. Thus the number of moved points is at most \(M_2(S)\).

The usual rank conditions suffice for points, pairs and triples. For each linearly independent list of at most three source representatives, some linear map takes it to independent vectors, so failure of its required rank is a proper algebraic condition.

For a successful move \([\pi X]\mapsto[\pi Y]\) at \([\pi P]\), the three projected points are distinct. The center is fixed and the projectivity is invertible. They are collinear. Triple preservation recovers source representatives with
\[
                         Y=\lambda X+\mu P,\qquad \lambda\mu\ne0 .
\]
The coefficients are fixed once the three representatives are fixed. Any projectivity fixing each pencil line at \([\pi P]\) acts by a scalar on the vector quotient by \(\langle\pi P\rangle\). Divide a representing matrix by this scalar. Its resulting form is \(I+(\pi P)\ell\) for a covector \(\ell\) on \(\mathbb R^3\). Comparing coefficients along \(\pi X,\pi P\) gives the necessary equation
\[
                              \ell(\pi X)=\mu/\lambda .
\]

Fix a source center and prescribe four such moves with linearly independent \(X_1,\ldots,X_4\). The targets may be any eligible marks. Write \(b=(\mu_i/\lambda_i)_{i=1}^4\ne0\). The simultaneous equations require a zero determinant with the three rows of the \(3\)-by-\(4\) matrix whose columns are \(\pi X_i\) and the fourth row \(b\). This polynomial in \(\pi\) is nonzero. The restriction to the span of the four independent inputs can have arbitrary three rows in \(\mathbb R^4\), in particular three which, together with \(b\), form a basis. Relations involving \(P\) or the targets do not limit this choice of restriction. Exclude these finitely many zero sets, simultaneously for all centers and prescriptions. Successful inputs under any given map now have vector rank at most three. With at most four marks on each source line, at most two nontrivial target choices are available for each center and input. Thus at most \(16|S|^5\) four-move determinant exclusions suffice in that case.

For an affine source, use vectors with first coordinate one. One can require the third row of \(\pi\) to be strictly positive on every representative. This is an open condition containing the original first-coordinate functional. Triple preservation gives a bijection of all spanned source and image lines with their exact finite traces. Positive denominators preserve betweenness because a convex combination of source representatives projects, after division by the last coordinate, to a convex combination with the same positive support. A rational \(\pi\) exists for a rational source. One may choose \(\pi\) arbitrarily close to a faithful affine projection with denominator identically one. All affine division ratios on any finite list of marked lines are then arbitrarily close to their original values, by continuity. Projective cross-ratios are preserved exactly because the map on each marked projective line is nonsingular.

The fixed points of a nonidentity central map are its axis and its center. The four-point line cap consequently permits at most five additional fixed matches.

### Removing the center assumption

Intersect the open set just obtained with the nonempty Zariski-open set in the [generic projection bound for arbitrary projectivities](generic-projective-matches.md). Its conclusion is that any nonidentity plane projectivity \(g\) satisfies
\[
                        |g(\pi S)\cap\pi S|\le4M_2(S).
\]
Here is the five-point test behind the factor four. For a proposed set of five matches \(X_i\mapsto Y_i\) with any four input lifts independent, use the cross-ratios of the four pencil lines at each projected input pivot \(i\). Write \(D^X_{ijk}=\det(\pi X_i,\pi X_j,\pi X_k)\), and similarly for the outputs. A match requires
\[
 D^X_{ijk}D^X_{ilm}D^Y_{ijl}D^Y_{ikm}
 =D^Y_{ijk}D^Y_{ilm}D^X_{ijl}D^X_{ikm}.
\]
Genericity makes every equality that holds for a realized match a polynomial identity. For any identity between products of such nonzero determinants, every triple span on the left occurs on the right. Otherwise quotient the source by a vector in that span outside every triple span on the right, then project generically to \(\mathbb R^3\). The left vanishes and the right remains nonzero.

The ten input triple spans are distinct. Thus the spans of \(X_i,X_j,X_k\) and \(X_i,X_l,X_m\) must be the two output triple spans from the right. Using \(j\) as pivot forces the span of \(Y_i,Y_j,Y_k\) to be either that of \(X_i,X_j,X_k\) or that of \(X_j,X_l,X_m\). The two pivot tests together force each output triple to have precisely the corresponding input span. Intersecting the three triple spans through \(X_i\) within a four-vector input basis gives \([Y_i]=[X_i]\). The projected inputs contain a projective frame, so \(g\) is the identity. Finally, a set of more than \(4M_2(S)\) successful inputs contains four independent representatives and a fifth point outside all four of their triple planes. This proves the bound, including fixed matches.

## Plane sections of the four-height sign-lattice construction

Use the [four-height sign-lattice construction](popular-translations-sign-lattice.md) before its final planar projection. Its occupied heights in \(\mathbb R^{d+1}\) are \(0,1/2,2/3,1\). After undoing the uniform spatial scalings at heights \(1/2\) and \(2/3\), each of the lower three levels belongs to one coset of an integer lattice \(\Lambda\), a Euclidean ball of radius \(R+12\le2d+12\), and a squared-norm interval of length \(w=d/200\). Distinct points in a coset have separation at least \(s=\sqrt d/10\).

Consider an affine two-plane within one of the lower levels, after undoing its scaling. For any distinct section points \(x,y\),
\[
        2x\cdot(x-y)=\|x-y\|^2+\|x\|^2-\|y\|^2 \ \ge s^2-w>0.
\]
Every section point is therefore a strict exposed vertex of the convex hull, using its own linear functional \(x\cdot(\,\cdot\,)\). For \(m\ge3\) points the section gives the vertices of a strictly convex polygon. Its \(m\) counterclockwise oriented edge vectors are distinct because two edges with the same orientation would lie in a single supporting face. Each vector belongs to \(\Lambda\) and to the common two-dimensional direction space. These nonzero vectors are pairwise \(s\)-separated and have length at least \(s\).

There are at most \((1+2r/s)^2\) such vectors of length at most \(r\), by disjoint radius-\(s/2\) disks in their direction plane. If their lengths in increasing order are \(l_j\), then \(l_j\ge s\sqrt j/3\) since \(l_j\ge s\). The perimeter is at least \(2s m^{3/2}/9\). It is at most \(8(R+12)\). In orthonormal coordinates on the two-plane each coordinate has total variation around a convex polygon equal to twice its range, and each range is at most \(2(R+12)\). Hence \(m\le[36(R+12)/s]^{2/3}=O(d^{1/3})\). For \(m<3\) the bound holds as well. This version of the classical convex lattice polygon argument uses the minimum lattice separation and thus applies to all the plane directions in the construction. [Jarník, 1926](https://www.dml.cz/manakin/handle/10338.dmlcz/500690)

At height one, all coordinates of all endpoints and trisections are in \(\{-1,-1/3,1/3,1\}\). Two coordinate functionals give an injective projection on any fixed affine two-plane, using two independent coordinate restrictions on its direction space. Its section therefore contains at most \(4^2=16\) points. A two-plane transverse to the heights meets each occupied level in a line. The lower levels are each capped at two. On either side of the point on a line closest to the origin, the squared-norm increase between distinct points is at least their squared separation \(s^2>w\). The top level is capped at four as the union of subsets of two spheres. The transverse plane holds at most \(2+2+2+4=10\) points. A projective two-plane meeting the source affine chart meets it in an affine two-plane. Those missing the chart contribute nothing. This proves \(M_2(S)=O(d^{1/3})\).

## The heavy pairs and the retained parameters

In the cited construction let \(N=\max(|Q|,|W_1|,|W_2|)\), let \(\theta>0\) be its absolute density constant, and let \(h\) be the number of retained sign endpoints. For sufficiently large multiples \(d\) of three, its bounds are
\[
   h\ge\theta\,2^{2d/3-3},\qquad N\le n=|S|\le4N,\qquad
   \log n=\tfrac d2\log d+O(d).
\]
Each endpoint is joined to at least \(\theta N\) roots on complete spokes. Cauchy–Schwarz and a pigeonhole over the \(d+1\) possible endpoint dot products supply a common value \(J\) and at least
\[
     |F|\ge\frac{\theta^2h^2}{8(d+1)}
           \ge\frac{\theta^4\,2^{4d/3-9}}{d+1}
\]
distinct outer-endpoint pairs. Each pair has at least \(\theta^2N/4\ge n/q_0\) common roots, with \(q_0=\lceil16/\theta^2\rceil\). Both trisections are included at height one. Distinct pairs span distinct lines because their outer endpoints lie on one sphere. Distinct top-level points are on distinct lines from every bottom root by the heights.

Apply both projection bounds with positive denominators. All four-line traces, common roots, designated outer endpoints and radial properties survive. The spokes have ordered cross-ratio \(1/2\) in the convention \([a,b;c,d]=((c-a)/(c-b))/((d-a)/(d-b))\), listing the outer endpoints \(0,1\) before the inner parameters \(1/2,2/3\). The horizontal marked pairs and their trisections similarly have ordered cross-ratio \(1/4\). The estimate for \(n\) gives \(d=(2+o(1))\log n/\log\log n\). Thus the number of heavy lines has logarithm at least \(((8/3)\log 2-o(1))\log n/\log\log n\), and every nonidentity projectivity obeys the stated bound.

To compare the two labeled planar realizations, fix a rational faithful affine projection \(\pi_0\) of the same source, with homogeneous denominator identically one. At each of the \(h\) retained endpoints \(p\), the homotheties centered at \(\pi_0(p)\) with factors \(1/2\) and \(1/3\) each move the same at least \(\theta N\ge\theta n/4\) distinct roots to their respective inner witnesses. Choose the generic rational projective \(\pi\) arbitrarily close to \(\pi_0\). Every nonzero signed triple determinant retains its sign on a sufficiently small neighborhood, simultaneously for all triples. The original zero determinants stay zero since the original collinear triples are preserved. Thus the two realizations agree in signed planar order type. On each spanned line the correspondence between the two realizations is the composition of two projective isomorphisms via the source line, preserving every ordered cross-ratio of its marks exactly. In the fixed affine chart one may additionally preserve both spoke division parameters within any prescribed tolerance \(\eta_n>0\) of \(1/2,2/3\). The unperturbed homotheties used the common affine denominator across different lines. Varying that denominator gives the simultaneous bound on all central maps.

The four-line construction requires no padding. Its separate translation corollary enlarged some sets to equal size. For optional padding here, choose rational source points successively outside the affine spans of all sets of at most three earlier points. These finitely many flats are proper in the source dimension. Every plane containing a new point has at most five points in the final configuration. At the time its last-added point was chosen, the earlier points in that plane must all have been collinear, hence numbered at most four. No new collinear triple appears. Thus even with padding the plane-section bound and projection conclusion persist. Padding by \(O(n)\) retains fixed positive common-root density with the corresponding constant change.

The construction supplies a growing, subpolynomial family of heavy pairs at one fixed positive density. Whether a polynomial number of heavy pairs, or quadratic density of four-point lines, forces a suitable projective motion remains open.
