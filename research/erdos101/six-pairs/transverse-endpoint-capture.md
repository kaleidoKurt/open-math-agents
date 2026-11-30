# Recovering three injective labels from two transverse sets of endpoints

On a four-point line designate two endpoints from disjoint sets $A,C$, one further point $B$, and the remaining point $D$. These designations need not describe the order along the line. In a cap-four real point set, a fixed positive density of these lines is impossible when just the two endpoint sets have the transverse one-dimensional sampling property below. The other two point sets can be arbitrary. On the way to this contradiction one irreducible cubic gives **one set of injective group labels on a fixed positive fraction of the original lines**, with no label required for $D$.

The result applies to points within $K/n$ of two fixed rectifiable arcs, with bounded occupancy on the arclength scale $1/n$, if the two arcs have no common line on which both spend positive arclength. Arbitrary holes in the samples are allowed. There is also a finite formulation for pairs of Lipschitz graphs that may change completely with $n$. The hypotheses concern only a positive-density subfamily of designated lines. For triples without a fourth mark the argument gives cubic capture in its own right.

## A local theorem for two sets

Use a fixed bounded affine coordinate box for the three roles $A,C,B$. Suppose their three horizontal coordinate intervals are pairwise separated by at least $g>0$, and on the chosen lines the absolute slope is at most $\sigma$. In each of $A,C$ assume that

1. each vertical-coordinate interval $[k/n,(k+1)/n)$ contains at most $K$ marks, and
2. $|x-x'|\le K|y-y'|+K/n$ for every pair in that role, with $\sigma K\le1/4$.

All constants and the horizontal extent of the box are fixed. Neither interval estimate involves $B$ or $D$. Relabel the points into disjoint roles when necessary by independently coloring each physical point and retaining the designated pattern, at constant cost. Choose one record per original line, so every pair of roles determines at most one record.

**Claim.** If there are $\delta n^2$ original records for arbitrarily large $n$, one absolutely irreducible real cubic contains the three marks $A,C,B$ on at least $c n^2$ of those records, with $c>0$ depending only on the fixed data. Consequently, when each such line has a fourth mark in the original $n$-point set, their count is $o(n^2)$. The last implication uses the [exterior-fourth estimate](fourth-on-cubic.md). The smooth points of the cubic form an abelian group in which three distinct collinear points sum to zero. Using the inverse for the third role supplies the stated injective labels. A singular point cannot be one of three distinct intersections with a line, by multiplicity. [Green and Tao, Section 2](https://arxiv.org/pdf/1208.4714#page=15)

### Counting small rectangles of input indices

Independently for each input role, choose one parity of the $1/n$ bins and one representative from each occupied chosen bin. Each designated input survives with probability at least $1/(2K)$, so some choice keeps a fixed positive density. Distinct surviving $y$-values in either role are at least $1/n$ apart. Split each vertical coordinate interval into blocks of length $H/n$, where $H$ will be a sufficiently large **fixed** integer. There are $O(n/H)$ blocks on either side and each has $O(H)$ marks. A block pair can therefore contain at most $C_0H^2$ records.

A fixed third mark $b$ visits only $O(n/H)$ block pairs. To see this, hold the $A$ block fixed. Two of its marks $a,a'$ on lines through $b$ are at distance $O(H/n)$ from one another. The horizontal separation from $b$ shows the slopes of $ba$ and $ba'$ differ by $O(H/n)$. For their respective endpoints $c,c'$ in the other role, bounded horizontal extent then gives

$$
 |y_c-y_{c'}|\le \sigma |x_c-x_{c'}|+O(H/n)
                 \le \sigma K |y_c-y_{c'}|+O(H/n).
$$

They therefore belong to only $O(1)$ different $C$ blocks. Summing over $b$ gives $O(n^2/H)$ memberships of third marks in block pairs. Pairs containing more than $MH$ third marks account for only $O(n^2/M)$ records. Pairs with fewer than $h H^2$ records account for $O(hn^2)$ records. Choose $M$ large and $h>0$ small using the retained density. There remain $\gg n^2/H^2$ block pairs, each carrying at least $hH^2$ records and at most $MH$ third marks. All constants here are independent of $H$.

### Turning a real pencil into exact scalar labels

In such a block pair choose a native line $a_0 c_0$ of slope $m_0$. Set

$$ z(p)=y_p-y_{a_0}-m_0(x_p-x_{a_0}),\qquad U_i=nz(a_i),\quad V_j=nz(c_j). $$

These coordinates are $O(H)$ on the two input blocks. The $U_i$ are separated by at least $1/2$, as are the $V_j$. Indeed $|\Delta z|\ge(1-\sigma K)|\Delta y|-\sigma K/n$. For a third mark $b$, set $w_b=nz(b)$ and $\lambda_b=(x_b-x_{a_0})/(x_{c_0}-x_{a_0})$. Throughout the box $\lambda_b$ is bounded and separated from both zero and one. On any native line $(a_i,c_j,b)$ we have the exact interpolation equation

$$
 w_b=(1-\lambda_{ijb})U_i+\lambda_{ijb}V_j,
 \qquad \lambda_{ijb}=\frac{x_b-x_{a_i}}{x_{c_j}-x_{a_i}}.
$$

The two endpoint abscissae vary by $O(H/n)$ within their respective blocks. Hence $|\lambda_{ijb}-\lambda_b|=O(H/n)$, $w_b=O(H)$, and replacing $\lambda_{ijb}$ by $\lambda_b$ costs $O(H^2/n)$ in the displayed equation.

For each fixed $H$, all sufficiently large $n$ have the following property on **every** surviving block pair. Its native records admit an exact assignment of distinct real scalars $U_i$ and distinct real scalars $V_j$ to the two roles and affine maps

$$
 V_j=m_b U_i+t_b,\qquad m_b=(\lambda_b-1)/\lambda_b\ne0 .
$$

Indeed a sequence of exceptions would have a subsequence with identical finite named incidence pattern, since the numbers of marks are bounded in terms of $H$. The compact bounds and separation above give limiting labels, slopes and intercepts satisfying every equation of that pattern exactly. These limiting labels may now be used on each **original** realization of that same finite pattern. All subsequent cubic deductions take place on the original plane points.

Discard third marks with fewer than $hH/(2M)$ native records. The others carry at least $hH^2/2$ records. An affine map in the limiting assignment supports at most $O(H)$ input pairs, since its first coordinate determines the second. Native pairs of different third marks are disjoint. Thus only $O(1)$ of the retained marks give any one map, and choosing a richest representative per map leaves $\gg H$ distinct maps each carrying $\gg H$ native records.

By the rich-lines-in-grids theorem, $\gg H$ of these maps are parallel or concurrent in the scalar coordinate plane. Apply the quantitative version to $X\times X$ for $X=\{U_i\}\cup\{V_j\}$. Its side length and the number of distinct rich maps are both comparable to $H$, and every map has a fixed positive richness fraction. The lower bounds for a parallel or concurrent family are then both of order $H$. [Petridis, Roche-Newton, Rudnev and Warren, Theorem 2.3](https://arxiv.org/pdf/1911.03401#page=4)

In the parallel case the common slope $m$ gives the group law $mU_i+t_b=V_j$ with three injective lists. In the concurrent case let $(u,v)$ be the common scalar point. Then $m_b(U_i-u)=V_j-v$ gives the multiplicative group of nonzero reals. Discard the common zero cell if present. Distinct lines in this pencil have distinct slopes. These laws apply to $\gg H^2$ of the native records. Using $V_j-mU_i=t_b$, or $(V_j-v)/(U_i-u)=m_b$, makes the two physical endpoint pools the two input roles of the group table.

### One group law on the original family

Within each surviving block pair the three physical roles total $O(H)$ marks. For a sufficiently large fixed $H$, the [group-table capture theorem](group-table-capture.md) puts three marks from each of $\gg H^2$ native records on a single absolutely irreducible cubic. At least ten different $A$ marks occur on it, since one row has only $O(H)$ columns. Choose ten of these, the cubic, and one captured native record per block pair.

Across all pairs there are at most $C_H n$ choices of ten row marks in a common block, since $H$ is fixed. There are at least $b_Hn^2$ chosen records in distinct block pairs. Discard row choices used fewer than $b_Hn/(2C_H)$ times. All records for a remaining choice have the same cubic by Bézout, and occur in different column blocks since the row block is determined. Thus that cubic contains at least $b_Hn/(2C_H)$ distinct $C$ marks. Only $O_H(1)$ absolutely irreducible cubics can have this many $C$ marks: count their ten-element subsets, each belonging to at most one such cubic. One cubic carries an original triple on $\gg_H n^2$ different lines. This proves the claim, including the positive fraction in the full configuration. An alternative uses the same block-membership estimate for $D$ on a patch horizontally separated from both endpoints. It leaves $O(H)$ marks in every role in a dense block pair, where the local group labels and the exterior-fourth estimate already give a contradiction.

## Two rectifiable arcs, including microscopic position errors

Let the two input pools be assigned to fixed simple compact rectifiable arcs, with their arclength parametrizations. Assume every assigned point is within $K/n$ of its specified parameter point and each arclength interval of length $1/n$ has at most $K$ assigned points. The two arcs may be the same. Assume there is **no one line** for which both parameter preimages have positive measure. For example one arc may be nonalgebraic and have zero arclength on every line, while the other may include straight segments. Then there are $o(n^2)$ four-point lines using one mark from each pool and two arbitrary additional marks, with the four physical marks distinct.

First consider regular $C^1$ arcs. If the conclusion fails, fix disjoint physical roles as above and take a subsequential weak limit of the uniform probability laws on the native triples, recording the two parameters and the third point in the compact real projective plane. The parameter-pair marginal is dominated by a constant times product arclength measure. This follows on parameter rectangles from pair uniqueness and the bin counts, and extends to Borel sets. Each marginal of an input and the third point is likewise bounded by a constant times the product of length and a weak limit of the third-point counting measure normalized by $n$. One way to see this is to dominate the finite edge measure by the product of the two normalized role counting measures divided by the edge density, then take weak limits of both products. The three limiting points are almost surely distinct: both arcs are injective, and a prescribed point has zero parameter measure. Collinearity passes to the limit.

The limiting chord is almost surely transverse to both arcs. Each simple arc has at most countably many lines with a positive-measure preimage, since preimages of distinct lines meet in at most one point. For fixed first parameter, the probability in the product measure of its tangent containing the second point vanishes unless this tangent belongs to the countable list for the second arc. For any line on that list, the first point belongs to its zero-measure fiber by the assumption on common lines. The same reasoning with the arcs reversed rules out tangency at the other endpoint.

Take a support triple having the preceding properties and choose an affine chart finite near all three, with the chord horizontal. On its small neighborhoods the chart is a smooth bijection with bounded differential, preserving the scale of allowed perturbations. The three horizontal intervals are separated. The derivative of the vertical coordinate along each input arc is bounded away from zero on smaller parameter intervals, so the arcs are Lipschitz graphs over the vertical coordinate. Bounded perturbations give $|\Delta x|\le K'|\Delta y|+K'/n$ and $O(1)$ marks per vertical bin. Choose the neighborhoods small enough that the slopes of native chords satisfy $\sigma K'\le1/4$, using a graph constant and derivative bound fixed on a larger neighborhood. This open patch carries a fixed positive fraction of native records along the subsequence. The local theorem applies.

For a rectifiable arc its arclength parametrization $\gamma$ is Lipschitz and has speed one almost everywhere. Here is a direct way to pass to local graphs. For any $\epsilon>0$ choose a compact set $G$ of parameters of complement length below $\epsilon$, on which the derivative is continuous, has norm one, and the differentiability estimates at points of $G$ are uniform. This follows by Rademacher, Lusin and Egorov. Discard the marks in bins disjoint from $G$, at most $O(K\epsilon n+K)$ marks. Each loss costs at most $n$ native lines. For each remaining mark use a parameter in $G$ at distance at most $1/n$ from its original parameter. This adds at most $1/n$ positional error and increases bin occupancy by at most a fixed factor. The resulting weak parameter laws are supported on $G$. At a support endpoint with a transverse tangent, uniform differentiability and continuity of $\gamma'$ on $G$ show that, between any two sufficiently close parameters of $G$ in that neighborhood, the signed vertical difference is bounded below by a constant times the absolute parameter difference. This yields precisely the Lipschitz graph and bin conditions used above. No extension of the curve outside $G$ is required. Choose $\epsilon$ using the original positive density before taking limits.

The bin bound may be relaxed to the following tail condition on each endpoint pool. Write $m_I$ for occupancy in the arclength bins of width $1/n$. It suffices that $\lim_{M\to\infty}\limsup_{n\to\infty}n^{-1}\sum_{I:m_I>M}m_I=0$. Discarding heavy bins then costs arbitrarily small quadratic density. For example $\sum_I m_I\log(1+m_I)=O(n)$ implies this condition.

### Samples on smaller-dimensional sets

There is a version for fixed regular $C^1$ arcs with samples on Cantor sets. Suppose both parameter sets are $c e_n$-separated, $e_n\asymp n^{-1/s}$ for a fixed $0<s\le1$, and every interval of radius $r$ about a sampled parameter contains between $c(r/e_n)^s$ and $C(r/e_n)^s$ samples for $e_n\le r\le1$. Allow physical position errors of $K e_n$. Require that no line have positive mass under both limiting input distributions along any relevant subsequence. This holds when one arc meets every line in at most countably many points because the upper interval bounds make both limiting measures nonatomic. In this variant pair-marginal domination uses the product of the limiting sample distributions, and the preceding countable-line argument still supplies a transverse patch.

Take parameter blocks of length $\rho=H^{1/s}e_n$. Each contains $O(H)$ points, and each role has $O(n/H)$ occupied blocks. For the latter assertion an occupied block's triple enlargement contains $\gg H$ samples, and the enlarged blocks have bounded overlap. These counts use the original sample sets and stay valid after restricting to the patch or thinning. For fixed $b$, the ray from $b$ through the $A$ block has angular variation $O(\rho)$; transversality at $C$ therefore allows only $O(1)$ column blocks. After constant thinning ensure that distinct chosen parameters differ by a sufficiently large multiple of $e_n$ to absorb perturbations in the normal projections. For example select one residue of the ordered sample indices modulo a fixed integer independently in the two input roles. In place of $nz$ use $z/e_n$. All projection coordinates stay bounded in terms of fixed $H$, remain separated, and the interpolation error is $O(\rho^2/e_n)=O_H(e_n)$. The same proof gives a global cubic on a positive fraction and excludes quadratic four-line density. Standard $2^k$ left endpoints of the level-$k$ middle-thirds Cantor intervals satisfy the sample hypotheses with $e_n=3^{-k}$ and $s=\log 2/\log 3$.

If the exponents $s_A<s_C$ differ, take the coarser mesh $e_C\asymp n^{-1/s_C}$. On a fixed transverse patch there are $O(e_C^{-s_A})$ occupied $A$ intervals of this width by the same enlargement count. Through a fixed third mark, each such interval meets only $O(1)$ possible $C$ intervals, each containing $O(1)$ actual $C$ marks. A given third and $C$ mark determine at most one native record. Thus each third mark contributes $O(n^{s_A/s_C})$ records, and the patch total is $O(n^{1+s_A/s_C})$. Swapping the two input roles handles the opposite inequality.

The exact rational check uses three configurations of 48 points each, with 25 prescribed four-point lines and generic fourth points. It enumerates all secants at each scale and checks both the finite interpolation error and all limiting label identities. Lean separately verifies the exact error formula, passage of a named equation to its limit, and the resulting affine-map identity. The geometric counting and cubic extraction above are written proofs. [Rational check](check_transverse_endpoints.py) · [Lean lemmas](TransverseEndpoints.lean)

The remaining question is how to obtain a pair of input sets with this local separation and concentration from the incidences alone, or how to retain injective scalar coordinates when many of the projected marks coalesce at every available common scale. [Exact registered curve-capture target](https://lefttosolve.com/p/Erdos101.erdos_101.R1.H1)
