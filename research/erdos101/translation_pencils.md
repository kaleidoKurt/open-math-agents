# Popular translations and a real conic comparison

## Tensor products with unequal factors

For finite nonempty \(A,B\) in a real vector space put \(s(v)=|(A+v)\cap B|/\sqrt{|A||B|}\). Assume every line contains at most four points of \(A\). For nonzero \(v\), a line parallel to \(v\) containing \(k\) points of \(A\) contributes at most \(k-1\le3k/4\) directed pairs \((a,a+v)\). Thus \(|A\cap(A+v)|\le3|A|/4\). There is at most one displacement \(v_*\) satisfying \(s(v_*)>\sqrt{7/8}\). Indeed, the unit indicator vectors of \(A+v\) and \(A+w\), for distinct \(v,w\), have inner product at most \(3/4\). If their inner products with the unit indicator of \(B\) both exceed \(\sqrt{7/8}\), their mutual inner product exceeds \(7/8-1/8=3/4\), by taking parallel and perpendicular components to that unit indicator. The same assertion holds if only \(B\) is capped, by interchanging the roles and reversing the shift.

Let \(A=\prod_{i=1}^d A_i\), \(B=\prod_i B_i\) in a direct sum, with every \(A_i\) or every corresponding \(B_i\) capped at four. The cap may be supplied by either factor separately in each coordinate. Suppose \(|A|,|B|\le n\). A displacement \(v\) between the two products has score \(\prod_i s_i(v_i)\). For fixed \(0<\delta\le1\), a displacement with at least \(\delta n\) representations has product score at least \(\delta\). All factors are at most one. Hence every individual score is at least \(\delta\), and at most

\[
 k_\delta=\left\lfloor\log(\delta)/\log\sqrt{7/8}\right\rfloor
\]

coordinates have score at most \(\sqrt{7/8}\). Every remaining coordinate is fixed to its unique preferred displacement. In a coordinate without such a displacement, every candidate is exceptional. The number of shifts of coordinate \(i\) with score at least \(\delta\) is bounded by \(\sqrt{|A_i||B_i|}/\delta\), since all their unnormalized multiplicities sum to \(|A_i||B_i|\). Consequently the total number of \(\delta n\)-popular vectors is at most

\[
 \sum_{\substack{I\subseteq[d]\\|I|\le k_\delta}}
   \prod_{i\in I}\frac{\sqrt{|A_i||B_i|}}{\delta}. \tag{1}
\]

Common fixed affine division with input and output products reduces to this result by separate nonzero scalar changes. Any additional restriction on which endpoint vectors may be counted only reduces their number. If each factor has bounded size and nontrivial coordinates have been retained, then \(d=O(\log n)\): every nontrivial coordinate has \(|A_i||B_i|\ge2\). Bound (1) is polylogarithmic in \(n\). If the maximum factor size is \(n^{o(1)}\), it gives \(n^{o(1)}\). A polynomial lower bound for general products therefore needs factors of polynomial size and cannot follow by taking many small copies of a seed.

For bounded alphabets this conclusion persists under larger deletions from the products. Let the actual root and output sets be subsets of the products and have size at most \(n\), where \(\sqrt{|A||B|}/n=\exp(o(d))\). A \(\delta n\)-popular displacement has product overlap at least \(\delta n/\sqrt{|A||B|}=\exp(-o(d))\), so at most \(o(d)\) coordinates are nonpreferred. There are only \(O(1)\) possible realized shifts per exceptional coordinate for bounded alphabets, even when their score is small. The entropy bound \(\sum_{j=o(d)}\binom dj O(1)^j=\exp(o(d))\) gives \(n^{o(1)}\) choices when the retained nontrivial coordinate count and the bounded alphabet sizes give \(\log n=\Theta(d)\). The subsets can be chosen adversarially.

### Arbitrarily sparse subsets of cap-four product factors

There is a stronger dimension-independent estimate. The root and output sets need not fill any positive fraction of their product boxes. For an integer \(k\ge2\) put \(E_k(A)=\sum_v r_A(v)^k\). Suppose \(A\) is any subset of a direct product of finite real-vector-space factors \(F_i\), each of size at most \(m\) and with at most four collinear points. Write

\[
 c=\cos(\pi/5)<1,\qquad \varepsilon_k=9m^2c^{\,k-2}.
\]

Whenever \(\varepsilon_k\le1\),

\[
 E_k(A)\le |A|^{k+\varepsilon_k}, \tag{3}
\]

uniformly in both the number of factors and the sparsity of \(A\). A finite planar linear image is also covered if the projection creates no new equalities between differences of points of \(A\), as holds for a generic projection of any finite box.

To verify (3), for arbitrary finite \(U,V\) first observe

\[
 \sum_x r_{U,V}(x)^k\le \sqrt{E_k(U)E_k(V)}.
\]

The left side counts ordered \(k\)-tuples of pairs \((u_i,v_i)\) with a common difference. Equivalently the tuples \((u_2-u_1,\ldots,u_k-u_1)\) and \((v_2-v_1,\ldots,v_k-v_1)\) coincide. The scalar product of the two tuple-count functions is bounded by the geometric mean of the two pure moments.

Induct on the number of factors, starting with a singleton product. Slice \(A\) at the last coordinate into sets \(A_a\). At fixed last displacement \(t\), apply the \(\ell^k\) triangle inequality to the sum of the functions \(r_{A_a,A_b}\) over \(a-b=t\), then apply the mixed bound and the inductive hypothesis per slice. For \(p=k+\varepsilon_k\), it suffices, after dividing by \(|A|^p\), to show for any nonnegative \(x_a=|A_a|/|A|\) summing to one that

\[
 \sum_t\left(\sum_{a-b=t}(x_ax_b)^{p/(2k)}\right)^k\le1. \tag{4}
\]

The empty set is immediate. Set \(f_a=\sqrt{x_a}\) and \(\sigma=1-\max_a x_a\). For nonzero \(t\), \(b_t=\sum_{a-b=t} f_af_b\le c\). To see this, translation by \(t\) on \(F_i\) induces a disjoint union of paths with at most four vertices each. Its symmetrized shift has tridiagonal entries \(1/2\) at adjacent vertices and zero elsewhere. On a path of length \(\ell\) in vertices it has top eigenvalue \(\cos(\pi/(\ell+1))\), as one checks with the orthogonal eigenvectors \((\sin(\pi sj/(\ell+1)))_{j=1}^{\ell}\), \(1\le s\le\ell\). The quadratic form at the unit vector \(f\) is precisely \(b_t\). There is also the point-mass bound \(b_t\le 2\sqrt{\sigma}+\sigma\): write \(f\) as its largest coordinate plus a remainder of norm \(\sqrt\sigma\), expand its scalar product against its translate, and use that the largest coordinate cannot pair with itself for \(t\ne0\). Therefore \(b_t^k\le 9\sigma c^{k-2}\). The inner sums in (4) are bounded by \(b_t\) since \(p/(2k)\ge1/2\), and there are at most \(m^2\) different displacements. Their total nonzero contribution is at most \(\varepsilon_k\sigma\). The zero contribution is at most

\[
 \left(\sum_a x_a^{1+\varepsilon_k/k}\right)^k
 \le(1-\sigma)^{\varepsilon_k}\le1-\varepsilon_k\sigma.
\]

The final inequality is concavity for \(0<\varepsilon_k\le1\). This proves (4) and the induction.

Suppose \(Q,C\) each have at most \(n\) points, and \(h\) distinct shifts \(v\) satisfy \(r_{Q,C}(v)\ge\delta n\). If each of \(Q,C\) admits such a product model, even in different coordinates, their mixed moment gives \(h\le\delta^{-k}n^{\varepsilon_k}\). If only one admits such a model, use \(E_k(B)\le |B|^{k+1}\) for the unrestricted partner. This gives \(h\le\delta^{-k}n^{(1+\varepsilon_k)/2}\). Both apply after any separate nonzero dilations, hence to a common affine division ratio at arbitrarily placed endpoints. Set

\[
 k=\left\lceil2+\frac{\log(9m^2(1+\log(2n)))}{-\log c}\right\rceil .
\]

Then \(n^{\varepsilon_k}\le e\). For bounded factor cardinality \(m\), two product models give \(O_{m,\delta}((1+\log n)^{\log(1/\delta)/(-\log c)})\) endpoints and one gives \(\sqrt n\) times this bound. For \(m=n^{o(1)}\), these become \(n^{o(1)}\) and \(n^{1/2+o(1)}\), respectively. Both bounds allow arbitrary deletions from each original product. The proof only required that no translation path in an individual factor have five vertices.

For the alphabet \(\{0,1,3,4\}\) below there is a sharper previously published input. The map \((a,b)\mapsto a+3b\) on \(\{0,1\}^2\) preserves and reflects equality of pairwise sums, since the first digit in a sum ranges between \(0\) and \(2\). It therefore preserves all pure difference moments. De Dios Pont, Greenfeld, Ivanisvili and Madrid prove \(E_k(A)\le |A|^{\log_2(2^k+2)}\) for every subset of a binary cube and every \(k\ge2\). In the two-sided bound, taking \(k=\lceil\log_2(1+\log_2(2n))\rceil+1\) gives \(h=O_\delta((1+\log n)^{\log_2(1/\delta)})\), and one side gives \(\sqrt n\) times the same bound. This primary theorem supplies the binary case; the preceding weighted estimate is a self-contained extension to general finite factors. [De Dios Pont, Greenfeld, Ivanisvili and Madrid, *Additive energies on discrete cubes*](https://arxiv.org/abs/2112.09352)

For comparison \(A=B=\{0,1\}^d\) is capped at two, and every shift supported on exactly \(h\) coordinates with entries \(\pm1\) has exactly \(2^{-h}|A|\) representations. There are \(2^h\binom dh\) such shifts. For fixed \(h\), the \(\binom dh\) positive-support shifts form a cap-two endpoint set themselves. Thus fixed popularity can coexist with arbitrarily large fixed powers of \(\log n\), with the power depending on the fixed density. The displacement test in this example is a single fixed mixed affine output; extra distinct physical spoke layers require their own cap and support verification.

### Four-point spokes realizing the polylogarithmic lower bound

Fix \(h\ge1\) and \(d\ge h\). Let \(F=\{0,1,3,4\}\), \(Q=F^d\), and \(P=\{6\mathbf1_S:S\subseteq[d],\,|S|=h\}\). In \(\mathbb R^{d+1}\) take the four layers \(P\times\{0\},Q\times\{1\},(2Q)\times\{2\},(3Q)\times\{3\}\). A nonhorizontal line meets each layer at most once. The first layer has at most two points on any line, since an active coordinate there has two values, and the other layers have at most four by the same coordinate argument. A generic linear projection to the real plane preserves all distinct pairs and noncollinear triples of this finite union, consequently all line multiplicities and division ratios.

For \(p=6\mathbf1_S\) and a root \(q\in Q\) taking value \(4\) on all of \(S\), both \(q-p/2\) and \(q-2p/3\) lie in \(Q\). The next two points of the physical arithmetic progression from \((p,0)\) through \((q,1)\) are \((2q-p,2)\) and \((3q-2p,3)\); they belong to the indicated layers. Distinct such \(q\)'s lie on distinct spokes through \((p,0)\) because their intersections with the height-one plane differ. If \(n=3\cdot4^d+\binom dh\), every one of \(\binom dh\) cap-two endpoints thus has at least \(4^{d-h}\ge(4^{-h}/4)n\) distinct four-point spokes, all at the same physical division ratios. For every fixed \(h\), this gives \(\Theta_h((\log n)^h)\) true endpoints at a fixed positive density. The permissible density decreases with \(h\). The endpoint layer on its own has no four-point marks.

The accompanying integer verifier checks every line in each projected configuration and every prescribed spoke through a root. The cases \((d,h)=(2,1),(3,1),(3,2)\) have respectively \(50,195,195\) points, \(947,17007,17163\) distinct spanned lines, and \(4,16,4\) designated spokes per endpoint. All lines have at most four points. Run `python3 check_translation_pencils.py` from this directory.

## Endpoint, root and output energy bounds

Let \(P,Q,C\) be finite sets in a real vector space, let \(|P|=h\), \(|Q|,|C|\le n\), and fix nonzero real \(\alpha,\beta\). Suppose that each \(p\in P\) has at least \(\delta n\) points \(q\in Q\) with \(\alpha p+\beta q\in C\). Write \(r_A(v)=|\{(a,b)\in A^2:a-b=v\}|\) and \(E(A)=\sum_v r_A(v)^2\). Then

\[
 \delta^4 n^2 h^4\ \le\ E(P)\min\{E(Q),E(C)\}. \tag{2}
\]

Indeed, putting \(g(q)=|\{p:\alpha p+\beta q\in C\}|\) gives \(\sum_{q\in Q}g(q)^2\ge\delta^2nh^2\). For each ordered endpoint pair \(p,p'\), common \(q\)'s give distinct ordered representations in \(C\) of \(\alpha(p-p')\). The upper bound for the last sum is therefore \(\sum_v r_P(v)r_C(\alpha v)\le\sqrt{E(P)E(C)}\). Repeating the argument with the outputs as the roots, using \(q=(c-\alpha p)/\beta\), gives the bound involving \(E(Q)\). A fixed menu of \(k\) ratios can be partitioned according to a most frequent ratio at each endpoint, with density \(\delta/k\) and a factor at most \(k\) in the resulting endpoint count.

Since always \(E(A)\le |A|^3\), a hypothesis \(E(P)\le K h^{3-\eta}\) gives \(h\le(K\delta^{-4}n)^{1/(1+\eta)}\). A root or output energy bound \(E(Q)\le K n^{3-\eta}\) or \(E(C)\le K n^{3-\eta}\) gives \(h\le K\delta^{-4}n^{1-\eta}\). The first exponent is below \(0.9\) for \(\eta>1/9\), the second for \(\eta>1/10\).

In particular, if the endpoints are cap-four members of a plane algebraic curve of fixed degree \(D\), then \(h=O_{D,\delta}(\sqrt n)\), with unrestricted roots and outputs. If either the roots or the outputs are a cap-four subset of such a curve, then \(h=O_{D,\delta}(1)\). To check the common input, let \(A\) be any cap-four set on this curve, and factor a defining polynomial over \(\mathbb C\) without multiplicities. Remove the points on its complex linear factors, at most \(4D\) points in total: each complex line either cuts the real plane in at most one point or gives an ordinary real line there. A nonlinear irreducible complex plane curve cannot be invariant under a nonzero translation \(v\), because any of its points and all its integer translates give infinitely many points of the complex line in direction \(v\), forcing that line to be an irreducible component. Thus for each ordered pair of nonlinear irreducible components there is at most one translation carrying the first onto the second. Outside the at most \(D^2\) exceptional shifts, Bézout's theorem bounds the sum of all pairwise intersections of the untranslated and translated nonlinear components by \(D^2\). Reinserting \(4D\) points adds at most \(8D\) representations of any single shift. In the sum for the energy, exceptional shifts contribute \(O_D(|A|^2)\), and all other multiplicities contribute at most \((D^2+8D)\sum_v r_A(v)=O_D(|A|^2)\). Include the zero shift separately if the set lives entirely on linear factors. Hence \(E(A)=O_D(|A|^2)\), as required.

There is a geometric bound for endpoints, roots or outputs with few convex layers, with no algebraic degree assumption. For a finite real planar set \(V\) in convex position, every nonzero difference \(v\) occurs at most twice. Otherwise consider three pairs \(a_i,a_i+v\). Their lines parallel to \(v\) must be distinct, since three collinear vertices cannot be in convex position. Order the lines transverse to \(v\). The convex hull of the two outer segments meets the middle line in a segment \(J\) of vector \(v\) whose endpoints are strict convex combinations of the two outer starting and ending points respectively. The two middle vertices must be the two endpoints of the slice of \(\operatorname{conv}(V)\) by that line, since a point in the relative interior of the slice is not a vertex. Their segment has the same length and contains \(J\); hence it equals \(J\), contradicting extremality. Consequently \(E(V)\le3|V|^2\).

If \(A\) is covered by \(L\) convex-position classes, partition into disjoint subclasses \(V_i\) by assigning every point to a covering class. The \(\ell^2\) triangle inequality for the difference functions, followed by Cauchy–Schwarz for each mixed energy, gives

\[
 \sqrt{E(A)}
 \le \sum_{i,j}\|r_{V_i,V_j}\|_2
 \le \left(\sum_i E(V_i)^{1/4}\right)^2
 \le \sqrt 3 L|A|.
\]

The middle inequality follows by rewriting \(\sum_v r_{V_i,V_j}(v)^2=\sum_vr_{V_i}(v)r_{V_j}(v)\). Thus \(E(A)\le3L^2|A|^2\). Formula (2) yields \(h\le\sqrt3\,\delta^{-2}L\sqrt n\) for such endpoints, and \(h\le 3\delta^{-4}L^2\) for such roots or outputs. In particular an endpoint class count \(L=O(n^{2/5-\varepsilon})\) gives the exponent \(9/10-\varepsilon\). Peel a planar cap-four set by removing the entire convex hull boundary each time, including points in relative interiors of edges. In each full-dimensional layer, put the vertices in the first convex-position class and divide the at most two interior points of each edge between two further classes, taking at most one per edge in each. The supporting line of that edge witnesses that each assigned point is extreme in its class. A final collinear layer has at most four points and can be covered by two classes of size at most two. Thus onion depth \(t\) gives \(L\le3t\).

For arbitrary real cap-four sets, Mansfield and Passant's high-energy rich-line theorem gives \(E(A)=o(|A|^3)\). Thus (2) gives \(h=o(n)\) when the source and target come from a cap-four configuration. No fixed saving in the exponent of energy follows just from the cap. For example let \(b=2^d\) and let \(S\) be a largest squared-norm shell in \(\{1,\ldots,b\}^d\). Its size \(t\ge b^d/(1+db^2)\) tends to infinity, and every line contains at most two shell points by strict convexity. Also \(|S-S|\le (2b+1)^d=t^{1+o(1)}\), so \(E(S)\ge t^4/|S-S|=t^{3-o(1)}\). More generally \(|kS-kS|\le(2kb+1)^d=t^{1+o(1)}\) for every fixed \(k\). A generic planar linear projection preserves all existing additive relations, distinct points and noncollinear triples, so these examples apply in the real plane itself. They concern the energy barrier and do not establish any fixed-density popular-translation lower bound of polynomial size. [Mansfield and Passant, *A Structural Theorem for Sets with Few Triangles*, Theorem 5.4](https://doi.org/10.1007/s00493-023-00066-z)

The near-minimal sumset of cap-two sets is known from [Erdős, Füredi, Pach and Ruzsa, *The grid revisited*, Theorem 3.1](https://doi.org/10.1016/0012-365X(93)90155-M), and [Stanchescu, *Planar sets containing no three collinear points and non-averaging sets of integers*, Theorem 5(b)](https://doi.org/10.1016/S0012-365X(01)00441-1). The shell paragraph gives the elementary version used here.

## Rich projections from an arbitrary real conic

Let \(A\) consist of at most \(n\) points of a nonsingular real projective conic, and let \(P\) be a cap-four class of centers off the conic. If each \(p\in P\) lies on secants joining it to at least \(\delta n\) distinct members of \(A\) whose other conic intersection also belongs to \(A\), then \(|P|=O_\delta(\sqrt n)\). Other points of the ambient set may be arbitrary. The constants do not depend on the spacing of the configuration.

Choose projective coordinates with the conic parametrized by \([t:t^2:1]\), together with its point at infinity. A center \(p=[u:v:w]\) defines the projective involution on the parameter line represented by

\[
 I_p=\begin{pmatrix}u&-v\\ w&-u\end{pmatrix}.
\]

For example the secant of finite parameters \(a,b\) satisfies \(wab-u(a+b)+v=0\); solving for \(b\) gives the displayed Möbius map. The matrix is nonsingular exactly off the conic. The projective correspondence from the center plane to the trace-zero matrix plane is linear and invertible.

First, for each fixed \(0<\theta\le1\), there are \(O_\theta(n)\) real projectivities \(g\) of \(\mathbb{RP}^1\) carrying at least \(\theta n\) points of \(A\) back into \(A\), for \(n\) sufficiently large in terms of \(\theta\). Put the points of \(A\) in cyclic order. The \(s\ge\theta n\) matched input and output points come in cyclically the same order, or in reverse order. The sum of the positive cyclic rank gaps between consecutive matched inputs is \(|A|\), and likewise for the matched outputs measured in the appropriate orientation. At most \(2|A|/D\) matched edges have one of these two gaps larger than \(D=\lceil8/\theta\rceil\). At least \(s/2\) consecutive triples have both input gaps and both output gaps at most \(D\); each bad edge spoils at most two triples. There are at most \(2|A|^2D^4\) candidate ordered paired triples, by choosing a starting point on each side, one orientation, and four gaps. Each pair of triples determines at most one projectivity. Counting witnesses proves the bound, for example \(4D^4 n/\theta\).

Write \(h=|P|\) and \(d(a)=|\{p:I_p(a)\in A\}|\). Involution symmetry means the incoming and outgoing degrees coincide. Thus the sum over ordered \(p,q\) of the number of two-step paths \(a,I_q(a),I_pI_q(a)\in A\) equals \(\sum_{a\in A}d(a)^2\ge\delta^2 h^2 n\). At least \(\delta^2 h^2/2\) ordered pairs give a product with \(\delta^2n/2\) or more matches. There are at most \(h\) diagonal pairs, which are exactly the products giving the identity. For a nonidentity product \(g=I_p I_q\), \(\operatorname{tr}(I_p g)=0\) because \(I_p^2\) is scalar. On the trace-zero plane this is one proper linear equation unless \(g\) is scalar: writing a trace-zero matrix as \(\left(\begin{smallmatrix}u&v\\w&-u\end{smallmatrix}\right)\) tests the diagonal difference and both off-diagonal entries of \(g\). Thus the possible \(p\)'s lie on a projective line, which holds at most four centers; each \(p\) determines \(q\). The number of relevant ordered products is at most \(h+4O_\delta(n)\). This proves \(h=O_\delta(\sqrt n)\).

This theorem treats centers whose joining lines meet the same conic twice at marked points. Rich planar spokes do not in general force their two on-conic witnesses. For translations in the plane the product of two equal-ratio maps records the difference of their centers; the trace-zero factorization bound used here is no longer available. The general fixed-translation inverse problem remains distinct from this conic case.
