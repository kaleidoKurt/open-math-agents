# The inverse bounded-degree concentration question for Erdős 101

The registered statement `Erdos101.erdos_101.R2.H1.R1.H1.R4.H1` asks for constants \(d,\eta,N\) depending on a fixed positive density \(\tau\). The input is an \(n\)-point real plane set \(W\), \(n\ge N\), with no five collinear, and a specified family \(A\) of at least \(\tau n^2\) exact four-point lines. Every point is incident to at least \(\tau n\) members of \(A\). The conclusion requires one nonzero bivariate polynomial of degree at most \(d\) containing at least three points on each of at least \(\eta n^2\) lines **of the specified family**. Lines, conics, and reducible curves are allowed.

The registered `exists_min_degree_four_core` prunes every hypothetical counterexample to the original assertion to one meeting those degree and density conditions, with an adjusted positive density and a linearly large set of points. Combined with the separate mixed-curve exclusion in `mixed-cubic.md`, the inverse statement would imply Erdős 101 itself. Conversely, the original assertion makes its premise impossible for large \(n\). The inverse statement is therefore equivalent to the original problem, conditional only on the independent mixed-curve argument.

## A projection estimate for the anchored lower-bound examples

**Projection lemma.** For finite \(S\subset\mathbb R^q\), one can choose a linear map \(\pi:\mathbb R^q\to\mathbb R^2\) preserving all distinct pairs and noncollinear triples, and simultaneously satisfying the following for every \(D\ge1\) with \(b_D=\binom{D+2}{2}\le q+1\). For every nonzero real plane polynomial \(F\) of degree at most \(D\), the original points

\[
 \{s\in S:F(\pi(s))=0\}
\]

lie in an affine flat of dimension at most \(b_D-2\) (with the empty set harmless).

Indeed, any \(b_D\) affinely independent source points can be assigned arbitrary images by an affine map. Choose \(b_D\) target points with independent evaluations on the space of degree-at-most-\(D\) polynomials. Evaluations at all real points span the dual space, since a polynomial vanishing everywhere is zero. The determinant of these evaluations is consequently a nonzero polynomial in the affine-map coefficients. Translating all target points preserves independence, so a linear map also makes the determinant nonzero. Exclude its zero locus for each affinely independent tuple of this size, and for each of the finitely many applicable degrees. Include the usual distinct-pair and noncollinear-triple conditions. The product of the finitely many conditions is a nonzero polynomial, so some real linear map avoids every forbidden zero locus. The resulting map has the claimed properties, since any subset of affine dimension at least \(b_D-1\) contains \(b_D\) affinely independent points.

If the coordinates of \(S\) each take at most \(L\) values then every affine \(j\)-flat contains at most \(L^j\) points of \(S\). Some \(j\) coordinate projections are jointly injective on its direction space. In particular,

\[
 |Z(F)\cap\pi(S)|\le L^{b_D-2}.
\]

**Apply the lemma to the existing anchored examples.** Sections 1–4 of [the verified anchored construction](anchored_spheres.md) give \(T_k\subset\mathbb R^{6k}\) with parameter \(M=2^k\), cardinality \(n\) with \(\log n=6(\log2)k^2+O(k)\), and

\[
 |B|^2<16n,\qquad L_2(T_k)/n\longrightarrow\infty,\qquad
 E(T_k,B,W)\ge n^5\exp(-a\sqrt{\log n}).
\]

Before projection the factor coordinates are integers between \(3\) and \(3M\). The four anchor layers use scalars \(2,3,2,3/2\). Thus after uniform dilation by two, every coordinate in the full configuration is an integer between \(0\) and \(18M\). The projection lemma applies with \(L=18M+1\), preserving the exact energy and all anchor conditions. Every degree-\(D\) plane curve then contains at most

\[
 (18M+1)^{b_D-2} = \exp(O_D(\sqrt{\log n}))
\]

points of the entire projected set, for every fixed \(D\) and all sufficiently large \(k\). In particular, positive-power savings for energy fail even when **every** fixed-degree curve meets the configuration in \(n^{o(1)}\) points.

**Consequence for the exact quantifiers of R4.H1.** If \(q_4\) is the number of four-point lines, the opposite pair in any triangle incident to a fixed vertex lies on one of these lines. Each line offers at most six pairs. Hence \(E\le n(6q_4)^2\) and \(q_4\ge (n^2/6)\exp(-a\sqrt{\log n}/2)\). Choose a fixed absolute \(a'>0\) large enough that \(\rho_k=2e^{-a'k}\le q_4/n^2\) for all large \(k\). The registered pruning lemma gives a set \(W_k\) of size \(s\) and lines \(A_k\), with

\[
 \sqrt{6\rho_k}\,n\le s\le n,\qquad
 |A_k|\ge \tau_k s^2,\qquad
 \min_{p\in W_k}\deg_{A_k}(p)\ge\tau_k s,\qquad
 \tau_k=\rho_k/2=e^{-a'k}.
\]

We still have \(\log s=6(\log2)k^2+O(k)\). Every \(A_k\)-line containing three points of \(W_k\cap Z(F)\) uses three different pairs of such points and distinct lines use disjoint pairs. The number of captured lines is at most

\[
 \frac16(18M+1)^{2(b_D-2)}=\exp(O_D(\sqrt{\log s})).
\]

Thus \(A_k\) has \(s^{2-o(1)}\) lines with minimum degree \(s^{1-o(1)}\), while every fixed-degree curve captures at most \(s^{o(1)}\) lines. These examples meet the exact input at the displayed **decreasing** densities. They leave the fixed-positive-density assertion open. There is an explicit necessary tradeoff between its output constants. If \(N(\tau_k)\le s\) and \(\eta(\tau_k)\ge 1/s\), the required curve must capture at least \(s\) lines. The displayed inequality and \(\log M=k\log2\) force \(b_D-2\ge (3-o(1))k\) and hence \(D\ge(\sqrt6-o(1))\sqrt k\). If \(b_D>6k+1\), the degree bound is automatic. In particular, polynomial dependences \(N(\tau)\le \tau^{-O(1)}\) and \(\eta(\tau)\ge\tau^{O(1)}\) require \(d(\tau_k)=\Omega(\sqrt{\log(1/\tau_k)})\) along this sequence. Neither polynomial dependence is assumed in the registered problem.

## What incidence rigidity supplies

Write down all four 3-subsets of each line of \(A\). At each vertex there are at least \(3\tau n\) triples, each pair lies in at most two triples and intersecting triples on a single line occur in multiplicity at most three. In Dvir, Garg, Oliveira and Solymosi's Theorem 4.1 take \(d=2\), \(t=2\) and \(k=\lfloor3\tau n\rfloor\ge 6\). For each nonsingular realization of this pattern, their bound on its local complex realization-space dimension is

\[
\left\lfloor\frac{16n}{8+k}\right\rfloor.
\]

In dimension two their rank matrix consists of the derivatives of the affine collinearity determinants. Its kernel bounds the Zariski tangent-space dimension, and the same local dimension bound follows at singular points. The authors reserve “rigid” for nonsingular realizations. [Dvir–Garg–Oliveira–Solymosi, §4](https://arxiv.org/pdf/1610.08923#page=15).

## Bounded realization dimension allows unlimited geometric dispersion

**Proposition.** There are an absolute integer \(r\) and an increasing sequence of planar configurations \(P_n\), \(|P_n|=n\), with the following properties.

1. Every line contains at most three of the points in their union.
2. For every \(n\) in the sequence, the realization variety of **all** collinear triples of \(P_n\) is smooth of dimension exactly \(r\) at the given configuration, over \(\mathbb C\).
3. For each fixed \(D\), every nonzero polynomial of degree at most \(D\) vanishes at most \(M_D\) times on the **entire infinite union**, for some finite \(M_D\) independent of the polynomial.

In particular, a dimension bound uniform in \(n\), even with the simultaneous nonsingularity and line-cap hypotheses, cannot supply a positive fraction of the points on a bounded-degree algebraic curve. The example has only \(O(n)\) triple lines and has no four-point lines. It disproves the implication from the rigidity conclusion to algebraic concentration, leaving the positive-density hypothesis of the registered question open.

**Construction and counting.** Fix a sufficiently large absolute \(n_0\) independent of all degrees \(D\). Start with \(n_0\) points whose \(2n_0\) real coordinates are algebraically independent over \(\mathbb Q\). At stage \(n\) maintain at most three points per line and at most \(Kn\) triple lines for an absolute \(K\) chosen below. Let \(\mathcal L\) be the ordinary secants, of cardinality

\[
m=\binom n2-3t_3\ge n^2/3.
\]

The inequality holds for all \(n\ge n_0\) once \(n_0\) is chosen in terms of \(K\). In the projective completion at most \(n\) of these lines pass through any point. At an old point one counts the other endpoints. At an exterior point the endpoint pairs are disjoint. Applying the real Beck theorem in the dual plane gives at least \(c m^2\) distinct intersection points, for an absolute \(c>0\). One may take \(c=1/196\) once \(m\ge2n\), using [Payne–Wood, Theorem 12](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v21i2p12/pdf). Generic choice of the affine chart in the dual proves the same projective assertion.

The number of intersection points of more than \(K\) lines is at most \(\binom m2/\binom{K+1}2\). Choose an absolute \(K\) making this less than \(c m^2/2\). Omit the old points, the line at infinity, and all old triple lines. Each omitted line meets at most \(m\) arrangement nodes, since it is distinct from every ordinary secant. This removes at most \(n+(1+Kn)m=O_K(n^3)\) nodes. For all \(n\ge n_0\), at least \(b n^4\) affine candidates remain for an absolute \(b>0\). Each is incident to between two and \(K\) ordinary secants and to zero old triple lines. Adding it turns at most \(K\) ordinary lines into triple lines and creates no four-point line. Thus the induction works. Choose the next point uniformly from these candidates, conditional on all previous choices. This random process has a finitely branching infinite tree of possible outcomes.

**Dimension.** For each point after the seed, record any two of its incident old ordinary secants. Its position is the intersection of these two lines, hence a rational function with rational coefficients of the seed coordinates on an open neighborhood of the actual seed. This gives a rational parametrization of all nearby configurations satisfying the recorded collinearities, with inverse the projection to the seed. Any additional collinearity holding at the constructed configuration gives a rational identity in the seed coordinates, since these coordinates are algebraically independent over \(\mathbb Q\). Consequently the additional collinearities hold on the same neighborhood. Over \(\mathbb C\) the full incidence variety there is the smooth graph of the rational functions over an open subset of \(\mathbb C^{2n_0}\). Take \(r=2n_0\).

**Uniform bounds for curves.** A complex irreducible curve of degree at most \(D\) contains at most \(Dm\) candidate nodes. If it is not an ordinary line, intersect it with the \(m\) ordinary lines and use Bézout. If it equals one of those lines, each of its candidate nodes is also on another ordinary line. Conditional on the past, the next selected point therefore belongs to any fixed such curve with probability at most \(C_D/n^2\). The estimate also applies when the curve is determined by the past.

Put \(q=D^2+1\). A set of \(q\) distinct points determines at most one complex irreducible curve of degree at most \(D\) containing them, by Bézout. For each possible increasing \(q\)-tuple of indices with last entry \(s\), let \(C_I\) be this curve if it exists. For \(s\ge n_0\), the conditional probability of \(h\) or more future visits to \(C_I\) is at most

\[
\frac{1}{h!}\left(\sum_{j\ge s}\frac{C_D}{j^2}\right)^h
\le \frac{(2C_D/s)^h}{h!}.
\]

This follows by summing over ordered visit times and applying the one-step conditional bound repeatedly. There are at most \(s^{q-1}\) index tuples ending at \(s\). For \(h=q+1\) the sum over \(s\) of the resulting probabilities is finite. The finitely many tuples wholly in the seed cause no problem. By the first Borel–Cantelli lemma, almost surely only finitely many such tuples have an associated curve with \(h\) further visits. Also every single \(C_I\) almost surely has only finitely many visits, by the one-step bound and the same lemma. The index tuples are countable, so both statements hold simultaneously for every tuple. Thus, apart from finitely many exceptional irreducible curves, every irreducible curve of degree at most \(D\) contains fewer than \(q+h\) of the points. Each exception contains finitely many of the points. This gives a uniform finite bound, and passing to the at most \(D\) irreducible components handles every polynomial of degree at most \(D\). Intersecting the probability-one events for all positive integer degrees provides the asserted sequence.

## Why other inverse and removal theorems do not give the registered conclusion

- Bays–Breuillard calibrate finite sets on a two-dimensional factor by \(|X_i|\le N^2\), and their generic point-count scale for an irreducible relation \(V\) is \(N^{\dim V}\). The variety of ordered quadruples of distinct collinear points in \((\mathbf P^2)^4\) has dimension six, with two parameters for the line and one for each point. The scale is \(N^6=n^3\), while the registered premise supplies only \(\Theta(n^2)=\Theta(N^4)\). Even for triples the dimension is five. The finite set's line cap supplies combinatorial pair uniqueness without reducing the generic algebraic dimension of the fiber over two points. Moreover, the theorem's coarse general position bounds intersections with all low-complexity proper subvarieties. Failure of the registered conclusion merely bounds lines with three points on a given low-degree curve. It does not give that general position condition. See [Bays–Breuillard, Definition 1.7 and Theorem 1.11](https://arxiv.org/abs/1806.03422).
- Clique removal applied to the union of the edge-disjoint \(K_4\)'s in the two-point shadow produces noncollinear triangles, including many sharing vertices. Those triangles prescribe no new collinearity among their other points. Even forcing the grid used in classical cubic-interpolation arguments cannot be done from density of an abstract uniform linear hypergraph. There exist dense linear 3-graphs without any \(3\times3\) grid, and dense linear 4-graphs without any \(4\times4\) grid. Minimum linear degree follows after pruning for both examples. The 3-uniform example addresses a family of marked triples. The 4-uniform example addresses full four-line grids. Neither statement rules out a general \(3\times3\) subgrid of a four-line system after arbitrary marks are chosen. See [Gishboliner–Shapira](https://arxiv.org/abs/2010.14469) and [Füredi–Ruszinkó](https://arxiv.org/abs/1103.1691).
- In the real plane, Solymosi's theorem for dense collinear triples in mutually avoiding sets forces a finite Pappus configuration. The hypotheses include mutual avoidance, and the conclusion is finite. His conic-density conclusion assumes one full part is collinear. Neither gives a curve carrying a density of triples in this input, whose line cap is four. See [Solymosi, introduction and Theorem 5](https://arxiv.org/pdf/2206.00889).
- Green's Problem 69 conjectures that a positive fraction of the points lies on a cubic under a positive density of collinear triples and a fixed line cap. This conjecture itself asks for unmarked points. Even a set of positive size on a cubic need not contain three points on many of the specified \(A\)-lines. The registered adjacent branch already isolates the two-marks-to-three-marks step. See [Green, Problem 69](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf).

An exact elementary condition does give capture. If a degree-\(D\) curve misses \(s\) points of \(W\), at most \(\binom{s}{2}\) of the specified lines have fewer than three marks on the curve. Charge each such line a pair of its exceptional points. Distinct lines receive distinct pairs. Thus a curve missing at most \(\sqrt{2(\tau-\eta)}n\) points guarantees the desired \(\eta n^2\) lines for \(0<\eta<\tau\). Obtaining the necessary concentration from the incidence assumptions remains open here.
