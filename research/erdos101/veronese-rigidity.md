# Quadratic rank, four-point lines, and rigidity of a real configuration

Let \(T=\{(x_i,y_i)\}_{i=1}^n\) have no five collinear points and let \(\mathcal H\) be a connected family of its four-point lines whose supports cover \(T\). Choose affine coordinates with all \(x_i\) distinct. Let \(E\subset\mathbb R^n\) be the space of functions which, on every support, are affine functions of \(x\). Thus \(1,x,y\in E\). Put \(s=\dim E\) and let \(h\) be the dimension of the span of all coordinatewise products \(fg\) for \(f,g\in E\). Let \(D\) be the four-term third-divided-difference matrix. We have

\[
 E=\{f:Df=D(xf)=0\},\qquad E\cdot E\subseteq\ker D.
\]

The first identity follows since the two local rows are independent and their common kernel is \(\langle1,x\rangle\) on that line. The second holds since a product restricts to a quadratic. Veronese lifting followed by design-matrix rank bounds is an established rich-line method. For a \((4,\kappa,1)\) design on \(n\) columns, the rank-only result gives \(\dim\ker D\le12n/\kappa\). The estimates below concern the actual space of coordinatewise products. [Dvir and Gopi, §§2–3](https://arxiv.org/abs/1412.1060) and [Dvir, Saraf and Wigderson, Corollary 1.4](https://arxiv.org/abs/1211.0330)

## A flag and its equality cases

Choose a basis for \(E\) starting with \(1,x,y\) for noncollinear \(T\). Let \(v_i\in\mathbb R^s\) be its evaluations at vertex \(i\), as a column. These points span \(\mathbb R^s\). They live in the affine chart with first coordinate one, and project to the original plane. In particular their projective lines contain at most four vertices. On a selected four-point support all \(v_i\) lie in one two-dimensional vector subspace with four distinct projective directions. Their symmetric squares span its entire three-dimensional space of quadratic tensors, by univariate quadratic interpolation. On the full set the span of \(v_i v_i^{\mathsf T}\) has dimension \(h\), by transposing the quadratic evaluation matrix.

Start with \(U_1\) spanned by one vertex. While \(U_j\) is proper, connectedness supplies a support with an old vertex \(a\in U_j\) and a new vertex \(b\notin U_j\). Adjoin \(b\) to obtain \(U_{j+1}\). For each \(j\) let \(S_j\) span all quadratic tensors \(v_i v_i^{\mathsf T}\) with \(v_i\in U_j\). Since the chosen support spans every quadratic tensor on \(\langle a,b\rangle\), the tensors \(ab^{\mathsf T}+ba^{\mathsf T}\) and \(bb^{\mathsf T}\) belong to \(S_{j+1}\) and are independent modulo the quadratics on \(U_j\). Hence

\[
 h\ge 2s-1.
\]

More precisely let \(c_j=\dim S_{j+1}-\dim S_j-2\ge0\). A new vertex may be scaled to \(b+u\) with \(u\in U_j\). Modulo the quadratic tensors on \(U_j\), its quadratic tensor has coordinates \((1,u)\) using \(b^2\) and the cross terms with \(b\). The rank of these images is the affine dimension of the various \(u\)'s plus one. It is at most \(\dim S_{j+1}-\dim S_j=c_j+2\). Thus all vertices first appearing at this step lie in a projective flat of dimension at most \(c_j+1\). For \(c_j=0\) this is the particular line through \(a,b\): the chosen four-point support has three new vertices there, since its intersection with \(U_j\) consists of its one old projective direction. The cap leaves room for at most these three new vertices.

Write \(e=h-(2s-1)=\sum_j c_j\). With at most \(3s-2\) exceptions, the full configuration in this universal lift lies on at most \(e\) projective flats of total projective dimension at most \(2e\). Indeed ignore the initial point and steps with \(c_j=0\), costing at most \(1+3(s-1)\) vertices; the other flats have total dimension at most \(\sum_{c_j>0}(c_j+1)\le2e\). In particular equality \(h=2s-1\) implies \(n\le3s-2\) and a cover by \(s-1\) four-point lines whenever \(s\ge2\).

Suppose all vertices belong to at least \(\kappa\) selected lines and \(n>3s-2\).

* If \(h\le2s\) and \(2\kappa\ge3s-2\), the universal lift is planar. The preceding cover gives one plane and at most \(3s-2\) outside vertices. Any outside vertex on \(\kappa\) four-lines needs at least \(2\kappa\) further outside vertices: each such line meets the plane at most once, and distinct lines through the vertex are otherwise disjoint. This is impossible. Hence for a noncollinear input \(s=3\), and every deformation of the ordinates with the abscissas fixed and the selected four-point lines preserved has the form \(y'_i=A+B x_i+C y_i\). The degeneracy \(C=0\) is allowed.
* If \(h\le2s+1\) and \(\kappa\ge3s-2\), the entire lift lies in a projective three-flat or in the union of two projective planes. A vertex outside two planes would require at least one further outside vertex on each of its \(\kappa\) lines, which is impossible; outside a single three-flat the previous two-per-line bound applies. If two planes are needed, every selected line lies in one of them, as a line meeting each only once covers at most two vertices. Connectedness then gives a common vertex of the two occupied planes. Their joint projective span has dimension at most four, so \(s\le5\).

These bounds apply when the quadratic image of the universal realization has small excess. The degree-based design bound alone does not ensure the assumed excess.

## A dimension-free upper bound for finite coordinate alphabets

Suppose \(S\) consists of \(m\ge2\) distinct points in a real vector space, with chosen coordinates in which each coordinate takes at most \(Q\ge2\) values on \(S\). The number of coordinates is arbitrary, and the allowed real values may vary independently between coordinates. Let \(H_2(S)\) be the dimension of the evaluations of polynomials of total degree at most two. Then for an absolute constant \(c>0\),

\[
 H_2(S)\ge c\left(\frac{\log m}{\log Q}\right)^2. \tag{1}
\]

Order monomials by total degree and then lexicographically. Greedily keep a monomial if its evaluation is independent of those of all preceding monomials. The selected exponent vectors form a finite divisor-closed set \(\mathcal B\): dependence of a divisor persists after multiplication, since the monomial order is compatible with products. All polynomials span the functions on a finite point set, by univariate interpolation in a separating linear coordinate. Hence \(|\mathcal B|=m\). Each exponent of a selected monomial is at most \(Q-1\), since the product of the linear factors associated with all values of that coordinate vanishes on \(S\). Exactly \(h_0=H_2(S)\) elements of \(\mathcal B\) have degree at most two.

Form a graph on the standard linear variables, with an edge for every squarefree quadratic in \(\mathcal B\). It has at most \(h_0\) vertices and at most \(h_0\) edges. Every exponent support in \(\mathcal B\) is a clique by divisor closure. Every nonempty subgraph of minimum degree \(d\) has at least \(d(d+1)/2\) edges. Successively removing a minimum-degree vertex thus gives an order in which each vertex has at most \(\lfloor\sqrt{2h_0}\rfloor\) later neighbors. In a nonconstant standard monomial choose the earliest variable. It has at most \(Q-1\) positive exponent choices and all the remaining nonzero exponents are among its later neighbors. Including the constant gives

\[
 m\le 1+h_0(Q-1)Q^{\lfloor\sqrt{2h_0}\rfloor}.
\]

Taking logarithms proves (1) since \(\log h_0=O(\sqrt{h_0})\) and \(Q\ge2\). For a full \(Q\)-ary product of dimension \(d\), \(\log_Q m=d\) and \(H_2(S)=O(d^2)\), so this Hilbert rank lower bound has the right order.

As a consequence, a real cap-four configuration in such coordinates has

\[
 L_4(S)\ \ll\ m^2\left(\frac{\log Q}{\log(2m)}\right)^2. \tag{2}
\]

The same numerical bound holds for any bijective image that preserves collinear triples in both directions, since the four-point-line count is invariant under such a bijection. For an affine projection with this property there is also a direct kernel argument in the image. Use a separating scalar coordinate \(x\) there. Every source affine coordinate is affine in \(x\) on every selected line, so the source products supply the full \(H_2\) in the kernel. For a general incidence-preserving bijection, apply the rank argument in the source before transferring the count.

For the finite count write \(L=L_4(S)\). When \(L<m^{3/2}\), (2) follows by enlarging the absolute constant, since \((\log(2m))^2/\sqrt m\) is bounded. Otherwise peel any vertex with fewer than \(L/(2m)\) surviving four-point lines, deleting each of its lines. At most \(L/2\) lines are lost, and the surviving \(m'\) vertices have \(m'\ge\sqrt{6L}\ge m^{3/4}\) by pair counting. The minimum surviving design degree is at least \(\kappa=L/(2m)\). From (1) and the design theorem,

\[
 c\left(\frac{\log m'}{\log Q}\right)^2\le H_2(S')\le\dim\ker D'\le12m'/\kappa\le24m^2/L.
\]

This proves (2) for every induced subset, using its own size and the same coordinate alphabet bound. In particular the ordinary little-oh conclusion holds whenever there is such a realization with \(Q=m^{o(1)}\), with no restriction on ambient dimension. A generic affine projection of an arbitrary starting set need not create this type of lift. The rich-line estimate is an inference from the existing design theorem and the elementary Hilbert-function bound; literature priority is not asserted.

## What finite-range deformations can distinguish

This consequence holds on every actual configuration in which each point belongs to at least \(\delta n\) selected four-point lines, for fixed \(\delta>0\). Fix \(Q\ge2\). Declare two vertices equivalent if every \(f\in E\) with at most \(Q\) values takes equal values on them. If \(m_Q\) is the number of joint classes, then

\[
 m_Q\le 1+h(Q-1)Q^{\lfloor\sqrt{2h}\rfloor},\qquad h\le12/\delta.
\]

Choose one separating function for each inequivalent pair of vertices. Their joint image has exactly \(m_Q\) points, coordinate alphabets of size at most \(Q\), and quadratic evaluation rank at most \(h\), since these coordinates all belong to \(E\). The footprint estimate above gives the claim.

Moreover, all but \(o_{\delta,Q}(n^2)\) selected lines lie entirely in one of these classes. The family of all these functions spans a space of dimension at most \(12/\delta\); choose a basis from the family itself. A selected line on which any basis function varies has three different values \(a,b,c\) from that function's alphabet. The corresponding physical points \(p,q,z\) satisfy \(z=(1-\lambda)p+\lambda q\) with \(\lambda=(c-a)/(b-a)\). This gives at most \(Q^3\) candidate ratios per basis function. Uniformly over \(\lambda\notin\{0,1\}\), only \(o(n^2)\) ordered pairs from a cap-four real planar \(T\) can give such a third point in \(T\). Indeed, grouping the pair sums by \(z\) and using Cauchy–Schwarz gives the square of this pair count at most \(n\mathcal E_+(T)\). The second Cauchy–Schwarz compares the mixed difference energy of the two nonzero dilates to their common self-energy. For cap-four sets \(\mathcal E_+(T)=o(n^3)\). One proof follows from BSG and the torsion-free Freiman theorem: a positive-density, bounded-doubling subset lies at fixed density in a proper progression of bounded rank. Each fiber along its longest side has at most four points by the line cap, so the longest side is bounded, contradicting unbounded subset size. Different selected lines give distinct ordered pairs. [Mansfield and Passant, Theorem 5.4](https://doi.org/10.1007/s00493-023-00066-z) and [finite energy argument, Section 6](anchored_spheres.md)

In particular, if Erdős 101 is false, some asymptotically extremal sequence has the following rigidity property. For each fixed \(Q\), eventually **every** locally affine function with at most \(Q\) distinct values is constant. To prove this let \(d_*=\limsup_n L_{4,\max}(n)/n^2>0\) and start with a sequence achieving \(d_*\). Repeatedly prune a vertex that belongs to fewer than \(d_*n/2\) surviving lines, using the original \(n\). If \(m=n-t\) survive, their line count is at least \((d_*-o(1))n^2-td_*n/2\). This is at least \((d_*/2-o(1))n^2\), so pair counting gives \(m\gg n\). The limsup bounds the surviving line count by \((d_*+o(1))m^2\). For \(x=t/n\) these inequalities force \(1-x/2\le(1-x)^2+o(1)\), hence \(x=o(1)\). The resulting sets are still asymptotically extremal and have minimum degree proportional to their size.

On the pruned sequence choose all surviving four-point lines as the selected lines. The bounded number of classes gives at most \((d_*+o(1))\sum_C |C|^2+o(m^2)\) internal lines. For example bound the cells of size less than \(\sqrt m\) by pair counting, and apply the definition of the limsup uniformly to the others. The cross-class lines are \(o(m^2)\). Since \(\sum_C |C|^2\le m\max_C|C|\), a largest class has \((1-o(1))m\) points. A vertex outside that class has at most one member of the class on each incident four-point line. Indeed two equal values of every basis function force constancy on that line. Each incident line would thus require two further outside vertices, disjointly across its line pencil. The positive minimum degree makes this impossible. This result does not supply a nonconstant finite-range function on an arbitrary configuration.

## Actual nearly quadratic examples have logarithmically large nullity

This argument uses the existing anchored two-sphere construction and its generic projection. Its preprojection set contains \(P=D_0\times D_0\), with \(D_0\subset[Q]^d\), \(d=3k\), \(Q=3\cdot2^k\). There are \(O(\sqrt n)\) supplementary axis points, \(\log n=2d\log Q+O(k)\), and its clean triangle energy is at least \(n^5\exp[-O(k)]\). A generic plane projection preserves all collinear triples and gives at most \(\exp[O(k)]=n^{o(1)}\) points on any conic. [Parameter and energy proof](anchored_spheres.md) and [projection bound](inverse-capture.md)

In particular there are at least \(n^2\exp[-O(k)]\) genuine four-point lines. For example, writing \(d_v\) for a four-line graph degree, each clean triangle count through \(v\) is at most \(n d_v/2\), and \(\sum_v d_v=12L_4\), giving energy at most \(3n^3L_4\). Delete low-degree vertices until all surviving vertices belong to at least \(\lfloor L_4/(2n)\rfloor\) surviving four-point lines. At most half of the original lines are lost. The largest connected component has at least \(n\exp[-O(k)]\) vertices: in a component of size \(s'\) no more than \((s')^2/12\) four-point lines can occur. The component inherits the same minimum degree and conic intersection bound.

In fact any retained subset of size \(n\exp[-O(k)]\) contains a part \(P'\) of the Cartesian core of size at least \(Q^{2d-C}\) for a fixed \(C\). At least \(\frac12 Q^{d-C}\) first coordinates \(u\) have a fiber of at least \(\frac12 Q^{d-C}\) second coordinates \(v\). This follows by bounding smaller fibers by their threshold and all others by \(Q^d\). A \(j\)-dimensional affine flat meets \([Q]^d\) in at most \(Q^j\) points, since some \(j\) coordinate functions are jointly injective on its direction space. Thus one can choose \(d-O(1)\) affinely independent good first coordinates, and equally many independent second coordinates in each of their fibers.

For these selected vertices, the tensors \((1,u)\otimes(1,v)\) are linearly independent. A dual functional selecting one independent first-coordinate vector separates its fiber, and the corresponding second-coordinate vectors are independent within that fiber. Consequently the evaluations of all products \(f(u)g(v)\) of affine functions on the source have rank at least \((d-O(1))^2\). All source coordinate functions on the full retained set are affine in the projected \(x\) along every retained four-point line: the original points really are collinear, and the generic scalar projection is nonconstant on the line. Hence these products extend to elements of \(E\cdot E\) on the full retained set, including its anchors. We obtain

\[
 \dim\ker D\ \ge\ h\ \ge\ (d-O(1))^2=\Omega(\log n).
\]

This realizes all the quadratic constraints, including their signs and multiplication identities, on an actual real configuration with a connected high-degree component and uniformly sparse conic intersections. All coordinate values on all five preprojection layers belong to a union of a fixed number of scalar copies of \([Q]\), so replacing \(Q\) by \(O(Q)\) covers the full construction. Equation (2) improves the deletion statement: for every fixed \(\epsilon>0\), **every** induced \(Y\) of size at least \(n^\epsilon\) has \(L_4(Y)\ll_\epsilon |Y|^2/\log n\), since \(\log Q=O(\sqrt{\log n})\). Thus the relative minimum degree tends to zero also on any such induced component. The construction does not rule out a conic-capture theorem at fixed positive density.

## The sign pattern as an exposed face

For the actual quadratic lift \(p\mapsto (1,x,y,x^2,xy,y^2)\), a line with affine equation \(\ell=0\) determines a nonnegative linear functional on the lifted vertices, given by \(\ell(p)^2\). Its zero set in their convex hull is the exposed face spanned by precisely the vertices on the line. The lift of a nonconstant line is affinely a parabola, so four members form a convex quadrilateral. The alternating dependency describes the meeting of its two diagonals. Every pair on a two-point line is a polytope edge, and every pair on a three-point line is a side of its triangular face. On a four-point line exactly its two diagonals fail to be edges. Thus the graph of the lifted convex hull has exactly \(\binom n2-2L_4\) edges. Distinct quadrilateral carrier faces have at most one common vertex. These exposed faces encode an order and positivity constraint absent from a scalar rank estimate.
