# All six pairs can be rich while all four triples have no external center

For a four-point carrier \(E\), count common neighbors outside \(E\) in the shadow of **all** four-point lines of the real planar set. Two constructions give the following results with no five points collinear.

| Number of designated four-point lines | External neighbors of every pair on every designated line | External neighbors of every triple on every designated line |
| --- | --- | --- |
| \(\exp(\Omega(\log n/\log\log n))\) | At least \(cn\), for one absolute \(c>0\) | Zero |
| \(n^2\exp(-O(\sqrt{\log n}))\) | At least \(n\exp(-O(\sqrt{\log n}))\) | Zero |

Both statements hold along unbounded sequences of sizes. The first disproves a pointwise promotion from six pair bounds to even one triple witness, and rules out bounding the number of such failures by any fixed power of \(\log n\). The second simultaneously misses the quadratic line count and linear witness count by subpolynomial factors. Neither gives a fixed positive fraction of \(n^2\) exceptional carriers. Even the abstract existence assertion at that density contains a classical conjecture.

## The exact combinatorial barrier

Let the shadow of a linear four-uniform hypergraph join two vertices that belong to an edge. An external common neighbor \(z\) of three vertices \(a,b,c\) on a carrier \(E\) gives three more carriers through \(za,zb,zc\). They are different from \(E\) and pairwise different, since otherwise two different carriers would contain the same two vertices from \(E\). Conversely, an edge on \(a,b,c\) and three distinct other edges on \(za,zb,zc\) supply such a witness, and linearity forces \(z\notin E\). This equivalence is exact even when the original family is not partite. Forcing **one** such configuration somewhere in an arbitrary positive-density linear four-system is precisely Conjecture 6 in Solymosi's Oberwolfach report, attributed to Frankl and Rödl. The all-four, linear-count question would imply it. [Solymosi, Oberwolfach Report 1/2006, p. 19](https://ems.press/content/serial-article-files/46029?nt=1#page=19)

The designated-role version also has an exact formulation. In a four-partite system with roles \(A,B,C,D\), project off \(D\), color each resulting triple by its original \(D\)-vertex, and denote its color class by \(M_d\). Linearity makes the projected system linear and each \(M_d\) a matching. For a native triple \(e=abc\) of color \(d_0\), its external common-neighbor count equals

\[
       |\{d\ne d_0:e\subseteq V(M_d)\}|.
\]

Only vertices of \(D\) can witness a triple meeting \(A,B,C\). Thus all designated counts vanish exactly when all the \(M_d\) are induced matchings in the projected triple system. Conversely any tripartite linear triple system partitioned into matchings gives a linear four-partite system by adjoining the corresponding color vertex to each edge. The induced-matching version appears explicitly as a Frankl–Rödl conjecture. The ordinary graph removal lemma controls pairs. On this projection the native triples number only \(O(n^2)\) among \(O(n^3)\) possible triples. [Mubayi, Pikhurko and Sudakov, Conjecture 10](https://pikhurko.github.io/E/MubayiPikhurkoSudakov11aim.pdf#page=3) · [Conlon, *Removal lemmas, dense and sparse*](https://www.icms.org.uk/sites/default/files/downloads/Conlon%2C%20David.pdf)

## A shared geometric construction

Use one base marker axis and six additional independent coordinates, one for each unordered pair of the four base roles. The four base markers are \(b_i=(i,0)\). For each pair \(s=\{i,j\}\) put \(q_s=(0,e_s)\), and put two distinct interior markers on each of the segments \(q_s b_i,q_s b_j\). Above every marker put a finite collection of spatial points, with at most two points on a line inside each collection. Points in the total space have coordinates consisting of the marker and the spatial coordinates. A fiber may have additional coordinates as specified below.

The only marker lines with four marks are the base line and the twelve specified spokes. Indeed, a line joining two distinct nonzero root-coordinate axes projects to a line meeting their union, and the union of all the axes, at only those two points. In the plane of one axis and the base axis, all markers lie on the base line and the two rays from that root to its base pair. A line different from those three meets their union in at most three points. The specified lines themselves have exactly four marks. Thus a four-line in the total space projects injectively onto one of these thirteen marker lines, and the total space has cap four.

In particular an external common neighbor for three base marks with different markers must itself have a **base** marker. A root marker can see only its two designated base roles. An interior spoke marker can see only its own base role. Distinct points in a single fiber cannot be joined in the four-line shadow. A finite set in the total space has a rational linear projection to the plane preserving distinctness and all noncollinear triples. Each failure imposes a proper algebraic condition, and there are finitely many. Collinearities and complete four-line traces survive this projection. The constructions below have rational coordinates before and after projection.

## Fixed positive pair-witness fraction

Use the established sign-lattice construction with finite sets \(P,Q,W_1,W_2\subset\mathbb R^d\), each capped at two. Every \(p\in P\) has squared norm \(d\). With \(N=\max(|Q|,|W_1|,|W_2|)\), at least \(\exp(\Omega(d))\) distinct \(p\)'s each have at least \(\theta N\) common inputs \(x\in Q\) for which \(x+p\in W_1\) and \(x+2p\in W_2\). Here \(\theta>0\) is absolute, \(|P|\le2^d\), and \(\log N=(d/2)\log d+O(d)\). Keep only these \(p\)'s. [Sign-lattice proof, equations (1) and (2)](../popular-translations-sign-lattice.md)

Take \(i=1,2,3,4\). The fiber over \(b_i\) contains the spatial points \(ip\) for all retained \(p\). The fiber over each \(q_s\) is \(Q\). On the spoke from \(q_s\) toward \(b_i\), at fraction \(t=k/(i+k)\), use the spatial fiber \((1-t)W_k\), for \(k=1,2\). These are distinct strictly interior markers, and every fiber has cap two. For an eligible root \(x\) the point on the segment from \(x\) to \(ip\) has spatial coordinate

\[
          (1-t)x+t i p=(1-t)(x+kp).
\]

Thus every eligible \(x\) in the root class \(q_{\{i,j\}}\) is an external neighbor for the \(i,j\) pair on the native line indexed by \(p\). All four points \(ip\), in their respective marker fibers, lie on this line. There are \(n=4|P|+6|Q|+12(|W_1|+|W_2|)\le34N\) marks for large \(d\), so every pair has at least \(\theta n/34\) witnesses.

Every line projecting to the base axis has spatial coordinate \(u+i v\). If it is a four-line, then \(\|u+i v\|^2=i^2d\) at all four indices. The quadratic identity holds identically, so its constant term gives \(u=0\). It follows that the four-line uses the same \(p=v\) at every base marker. A point of a base fiber outside the chosen line cannot be joined to any of its marks in a different base fiber. Together with the marker classification, this proves that all its native triples have zero external common neighbors. Its distinct designated carriers number \(|P|=\exp(\Omega(\log n/\log\log n))\). In this particular construction the total number of four-lines is also \(o(n^2)\). Each spoke carrier is fixed by one root and one base point, leaving at most \(12|Q||P|+|P|\) carriers overall.

## Near-quadratic line count and nearly linear witness pools

Take \(d\to\infty\), \(M=2^d\), and \(B=\{0,\ldots,M-1\}^d\). For \(v,w\in B\), pigeonhole the three integers \(R=\|v\|^2,S=\|w\|^2,J=v\cdot w\). There are at most \(H=(dM^2+1)^3\) bins. One contains at least \(M^{2d}/H\) pairs. At least \(M^d/(2H)\) velocities \(v\) each have at least \(M^d/(2H)\) eligible \(w\)'s in that bin. Indeed the velocities below this threshold contribute at most half the bin's lower bound, and each remaining velocity contributes at most \(M^d\) pairs. For large \(d\), \(R>0\).

Take base roles \(i=0,1,2,3\). Above \(b_i\) put the spatial vectors and one last scalar coordinate

\[
       (x,\|x\|^2-Ri^2),\qquad x\in\{0,\ldots,4M-1\}^d.
\]

Above each root \(q_s\) put \((z,\|z\|^2)\) for \(z\in\{0,\ldots,2M-1\}^d\). Between \(b_i\) and \(q_s\), now measure the fraction \(t=1/3,2/3\) **from the base**. At this marker put

\[
  (u,\|u\|^2-(1-t)Ri^2+t(1-t)K_i),\qquad
  K_i=S-2iJ+i^2 R,
\]

for \(u\in\{0,1/3,\ldots,(12M-1)/3\}^d\). Each fiber lies on a translate of the graph of a strictly positive definite quadratic form, so no three points in a fiber are collinear. The marker construction applies.

For each \(a\in B\) and good velocity \(v\), the four base points \(x_i=a+i v\) form a line. Indeed their last coordinate is \(\|a\|^2+2i a\cdot v\). The first two spatial points recover \(a,v\), so these are at least \(M^{2d}/(2H)\) distinct carriers. For each eligible \(w\) put \(z=a+w\) in the pair's root class. Since \(\|z-x_i\|^2=K_i\), the point on the spoke at fraction \(t\) has exactly the prescribed last coordinate, using

\[
 (1-t)\|x_i\|^2+t\|z\|^2=\|(1-t)x_i+t z\|^2+t(1-t)\|z-x_i\|^2.
\]

Its spatial coordinate lies in the chosen one-third grid. Thus every pair on every designated line has at least \(M^d/(2H)\) distinct external roots.

Every four-line projecting to the base axis has spatial velocity of norm \(\sqrt R\). Write its spatial coordinate \(a'+i v'\) and compare the quadratic coefficient of \(\|a'+i v'\|^2-Ri^2\) with its affine last coordinate. If three mutually adjacent base-fiber points occur at distinct times \(i<j<k\), their spatial distances are \(\sqrt R(j-i),\sqrt R(k-j),\sqrt R(k-i)\). Equality in the Euclidean triangle inequality forces their positions onto the same constant-velocity path. Their last coordinates then lie on that lifted line too. Any off-carrier point in a base fiber is therefore unable to witness a pair from different other times. The marker argument rules out all remaining witnesses to any native triple.

Here \(4(4M)^d\le n\le34(12M)^d\), so \(\log n=d^2\log 2+O(d)\) and \(H=\exp(O(d))\). The line and witness counts give the second row of the table. To check the density boundary directly, the full marker classification bounds the number of all four-lines by \((4M)^{2d}+12(4M)^d(2M)^d\), as each one is specified by two extreme-fiber marks. The \(24\) interior fibers each have \((12M)^d\) marks, so this total is \(o(n^2)\).

## A positive-density abstract family with almost quadratically many exceptions

There is an abstract linear four-system with at least \(12n^2/34^2\) carriers in which \(n^2\exp(-O(\sqrt{\log n}))\) designated carriers have **exactly** \(n/34\) external common neighbors for each of their six pairs and zero for every native triple. Thus even at fixed ambient density and fixed pair-witness fraction, no upper bound \(O(n^{2-\eta})\) for the exceptions, for any fixed \(\eta>0\), is possible in an abstract theorem. Their fraction can still tend to zero.

Keep just the four base fibers of the constant-speed construction and all their four-lines. Each base role has size \(q=(4M)^d\), a power of two. Add six root classes of \(q\) vertices and two private auxiliary classes of \(q\) vertices for each of the twelve designated base-role to root-class spokes. Identify each class with a separate copy of \(\mathbb F_q\). For each spoke include all \(q^2\) carriers whose four labels in its base, root and two auxiliary classes are

\[
               (a,z,a+z,a+\omega z),\qquad
               a,z\in\mathbb F_q,\quad \omega\notin\{0,1\}.
\]

Every pair of labels in different classes of this spoke determines the other two, by the nonzero determinants of the corresponding two forms. Different spoke blocks share at most one class; a spoke block meets the base system in just its base class. This gives a linear family on \(n=34q\) vertices with at least \(12q^2\) carriers. For a pair on a base carrier, every root in its designated class is a common neighbor. No other root or auxiliary vertex can meet both of its roles. Among the four base classes there is no external common neighbor by the constant-speed triangle argument above. This proves the exact pair and triple counts, and the base construction supplies the stated number of exceptions.

Every triple on a spoke carrier has at least \(q-1\) external witnesses in the fourth class of its own block. Thus the carriers with zero triple counts are exactly the base carriers. Their number is \(o(q^2)\) directly: the spatial endpoints at times zero and three determine a carrier, and those endpoints must agree modulo three in each coordinate because the velocity is integral at time one. This gives at most \(q\lceil4M/3\rceil^d\) base carriers.

This thickening cannot be represented by four-point lines of a cap-four real plane set. In just one spoke block, every pair from different classes lies on a specified four-line having one member from each class. The cap prevents any other member of the four classes from lying on that same line, or two prescribed carriers from coinciding. Projective duality would give a real four-net of order \(q\), which is impossible. [Torielli and Yoshinaga, Theorem 5.2](https://journalofsingularities.org/volume11/article2.html)

As an exact small test of the thickening, use \(q=5,\omega=2\), and the five disjoint base carriers \((a,a,a,a)\). The system has 170 vertices and 305 carriers. Enumeration found multiplicity one for every covered pair, five external witnesses for every base pair and zero for every base triple. The sparse base in this test isolates the effect of the added blocks.

## A sufficient condition for the positive-density triple conclusion

Let \(N(x)\) denote the shadow neighborhood of \(x\) in any linear four-system. Suppose the vertices can be partitioned into at most \(K\) classes such that two vertices in the same class have neighborhoods with symmetric difference at most \(\rho n\). For any \(0<\lambda<1\), at most

\[
                (2\rho+K\lambda/3)n^2
\]

carriers have a native triple with fewer than \(\lambda n/2-1\) external common neighbors. For a family of systems admitting a uniform \(K=K(\rho)\) at every fixed \(\rho>0\), this gives the desired conclusion after discarding an arbitrarily small multiple of \(n^2\) carriers.

Indeed, let \(x\) belong to a class \(C\) of size \(s\). For each \(y\in C\), at most \(\rho n\) carriers at \(x\) fail to have \(y\) adjacent to all three remaining vertices. Each failure uses a vertex of \(N(x)\setminus N(y)\), and those triples are disjoint by linearity. Summing over \(y\), at most \(2\rho n\) carriers at \(x\) can receive fewer than \(s/2\) common neighbors from \(C\). At most one counted common neighbor lies in the carrier, namely \(x\). Sum this bound over all \(x\) in classes with \(s\ge\lambda n\). The smaller classes contain at most \(K\lambda n\) vertices, each incident to at most \((n-1)/3\) carriers. This gives the bound. For example, choose \(\rho=\varepsilon/8\) and \(\lambda=\min(1/2,\varepsilon/K)\). For all sufficiently large \(n\), all four native triples on each surviving carrier have at least \(\lambda n/3\) external common neighbors.

The assumption concerns the actual neighborhoods of individual points. A graph regularity partition only bounds edge discrepancies between sufficiently large sets and does not supply this bound on symmetric differences. The finite real examples above have no prescribed global partition of this kind.

## Exact finite checks

The following checks enumerated all unordered point pairs after rational planar projection. Grouping each pair by its primitive integer line equation recovered full line traces. Intersecting the full four-line shadow neighborhoods, then removing the four original vertices, gave the reported counts.

| Fixture | Points | All actual four-lines | Designated lines | Pair counts checked | Triple counts checked |
| --- | ---: | ---: | ---: | --- | --- |
| Fixed-fraction marker construction | 246 | 111 | 3 | 18, all equal to 3 | 12, all zero |
| Constant-speed marker construction | 422 | 198 | 9 | 54, all equal to 2 | 36, all zero |

For the first fixture, use three coordinate basis vectors for \(P\), three additional coordinate basis vectors for \(Q\), and the full sets \(W_k=Q+kP\). Use the fractions in the proof, scale all coordinates by 60, and take the two projection rows from Python's `random.Random(731)`, drawing each entry with `randrange(10**8,10**9)`. For the second, use \(a\in\{0,e_1,e_2\}\), \(v,w\in\{e_1,e_2,e_3\}\) with \(v\ne w\), so \((R,S,J)=(1,1,0)\). Retain just their designated base lines, the required roots, and the two subdivision points on each required spoke. Scale by three and use projection seed 5901 with the same entry range. In both fixtures order coordinates as base-marker coordinate, six lexicographic unordered-pair markers, spatial coordinates, then the last scalar when present. The finite checks verify these two instances. The arguments above give the asymptotic statements.
