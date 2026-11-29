# Nearly quintic clean-triangle energy in the real plane

Let \(E(T,B,W)=\sum_{v\in T\setminus B} d_\Delta(v)^2\), with the three tests on each side of each noncollinear triangle exactly as in `Erdos101.erdos_101.R3.H2.R3.H2.R3.H3`. A side must contain exactly four points of \(T\), avoid every anchor, and have disjoint witness sets for **all six** pairs of its four points.

**Lower bound.** There is an absolute constant \(A\) and a sequence of finite real planar configurations with \(n=|T|\to\infty\) such that

\[
 |B|^2<16n,\qquad L_2(T)/n\longrightarrow\infty,\qquad
 E(T,B,W)\ \ge\ n^5\exp(-A\sqrt{\log n}).
\]

Every set in the sequence has at most four points on any line. All nonanchors have the exact four-anchor certificate required in H3. This estimate rules out a bound of order \(n^{5-\epsilon}\) for every fixed \(\epsilon>0\), even with anchor budget \(C=16\). The displayed lower bound alone permits \(E/n^5\to0\), so it does not settle the claimed little-o bound.

Solymosi and Stojaković used lattice points on a small union of concentric spheres and generic projection to give near-quadratically many rich lines with bounded occupancy. The construction below uses that geometric idea. The four axis copies, the proof of the exact clean-line conditions, and the three-block count of triangles are the arguments here that adapt it to H3. No literature-priority claim for those adaptations is needed. [Solymosi and Stojaković, *Many collinear k-tuples with no k+1 collinear points*](https://arxiv.org/abs/1107.0327)

## 1. Attach four anchors to a Cartesian square

Let \(D\) be a finite subset of a real vector space. Suppose \(|D|=r\) and some linear functional \(h\) takes the value 1 on every point of \(D\). Suppose also that every line contains at most four elements of \(D\). In the direct sum of two copies of the ambient space, put

\[
 P=D\times D,\qquad
 B=\{(2u,0),(3u,0),(0,2u),(0,3u/2):u\in D\},
 \qquad T=P\cup B.
\]

The map \(H=(h,h)\), applied to the first and second coordinates separately, has exactly five values on \(T\) when \(D\ne\varnothing\). They are

\[
 (1,1),\ (2,0),\ (3,0),\ (0,2),\ (0,3/2).
\]

In particular the five layers are disjoint. Hence \(|B|=4r\), \(n=r^2+4r\), and \(|B|^2=16r^2<16n\).

**No five on one line.** If \(H\) varies along a line, it is injective on that line. In the image, a line other than an axis meets the four axis values at most twice, once on each axis, and it can also contain \((1,1)\). An axis contains only two of the five values. Thus a line with varying \(H\) contains at most three points of \(T\). If \(H\) is constant, the line meets one layer at most. Each axis layer is a scaled copy of \(D\). Inside \(P\), at least one of the two coordinate projections varies along the line, so that projection is injective and gives at most four points in \(D\).

**Certificates.** For \(p=(u,v)\in P\), use

\[
 W(p)=\{(2u,0),(0,2v),(3u,0),(0,3v/2)\}.
\]

Give \(W\) any value outside \(P\), for instance the empty set. The four listed anchors occupy distinct layers. The first two have midpoint \(p\). Taking the last two with coefficients \(1/3,2/3\) also gives \(p\). Their two lines are distinct because their images under \(H\) are the different lines \(x+y=2\) and \(x+2y=3\).

**Ordinary lines.** Fix \(p=(u,v)\in P\) and \(a\in D\setminus\{u\}\). The line from \((2a,0)\) to \(p\) maps onto \(x+y=2\). The only possible third layer is \((0,2)\). Its unique prospective intersection is \(2p-(2a,0)=(2u-2a,2v)\), which could be in that layer of \(T\) only if \(a=u\). Thus this is a line with exactly two points of \(T\). Its unique core point and its unique anchor determine the counted pair. Consequently

\[
 L_2(T)\ge r^2(r-1),\qquad L_2(T)/n\ge r(r-1)/(r+4).
\]

**Exactly which core pairs are clean.** For distinct \(x,y\in D\), write

\[
 I(x,y)=\{t\in\mathbb R:(1-t)x+ty\in D\}.
\]

A line through two points of \(P\) stays in the layer \(H=(1,1)\), so it misses \(B\). The pair \((u,v),(u',v')\) gives a clean side precisely when

\[
 u\ne u',\quad v\ne v',\quad I(u,u')=I(v,v'),\quad |I(u,u')|=4.
\]

Indeed if a coordinate is constant then the two witnesses from that coordinate are shared. If both coordinates vary then each varies injectively with the line parameter. The intersection of the line with \(T\) is parametrized by \(I(u,u')\cap I(v,v')\). Each of those two sets has at most four elements, so their intersection has size four exactly in the stated case. For any distinct two of the four points, both coordinates differ and all four anchor layers are distinct. Their witness sets are therefore disjoint. This checks the full six-pair requirement independently of the chosen endpoints.

## 2. Make many triples with identical division parameters

Fix integers \(k\ge1\) and \(M\ge2\). Among ordered triples \((a,b,c)\in([M]^k)^3\), omit only those with \(a=b=c\). Group the remainder by the nine integer quantities

\[
 \sum a,\ \sum b,\ \sum c,\quad
 a\cdot a,\ b\cdot b,\ c\cdot c,\quad
 a\cdot b,\ b\cdot c,\ c\cdot a.
\]

Here \([M]=\{1,\ldots,M\}\). There are at most

\[
 Q=(kM+1)^3(kM^2+1)^6\le(2k)^9M^{15}
\]

groups and at least \(M^{3k}/2\) non-omitted triples. Some group \(F\) has size

\[
 f\ge M^{3k}/(2Q).
\]

Take three independently chosen elements \((a_j,b_j,c_j)\in F\), indexed by \(j=0,1,2\). Form three words of length \(3k\) by concatenating blocks in the following order.

\[
 x=(a_0,b_1,c_2),\qquad y=(b_0,c_1,a_2),\qquad z=(c_0,a_1,b_2).
\]

Every word has the same coordinate sum \(S\) and the same squared norm \(R\). Every distinct pair of the three words has the same scalar product \(J\). These quantities depend only on the chosen moment group. For any representative \((a,b,c)\in F\),

\[
 R-J=\tfrac12\bigl(\|a-b\|^2+\|b-c\|^2+\|c-a\|^2\bigr)>0.
\]

Thus the words are pairwise distinct. Reading the three blocks back in order recovers the three elements of \(F\), so this gives \(f^3\) distinct ordered triples.

Use the two sets of words

\[
 \begin{aligned}
 X&=\{3x:x\in[M]^{3k},\ \textstyle\sum x=S,\ \|x\|^2=R\},\\
 Y&=\{w\in\{3,\ldots,3M\}^{3k}:\textstyle\sum w=3S,\ \|w\|^2=5R+4J\},
 \qquad D=X\cup Y.
 \end{aligned}
\]

The two squared radii are \(9R\) and \(5R+4J\), which differ by \(4(R-J)>0\). Each sphere meets every real affine line in at most two points. Thus \(D\) has the required cap of four. The coordinate sum divided by \(3S>0\) is the required linear functional \(h\).

For each ordered triple just constructed, the endpoints \(3x,3y\in X\) have the two intermediate points \(2x+y,x+2y\in Y\). Both have coordinate sum \(3S\), squared norm \(5R+4J\), and coordinates between \(3\) and \(3M\). Therefore the parameter set for that edge is exactly \(\{0,1/3,2/3,1\}\). The same calculation applies to the other two edges.

Independently choose one such ordered triple for each factor of \(P=D\times D\). Pair corresponding entries to obtain \(f^6\) distinct ordered triples of points of \(X\times X\). Each coordinate changes along every edge. Both coordinate edges have the same four parameters, so Section 1 proves every side is clean in the exact registered sense. The three points are distinct and lie on the sphere of squared radius \(18R\), which excludes collinearity. Forgetting the order identifies at most six ordered triples. This proves

\[
 |\Delta_{\rm selected}|\ge f^6/6.
\]

## 3. Count the second moment with its actual normalization

The selected triangles are supported on \(|X|^2\le M^{6k}\) vertices. The sum of their vertex degrees is three times their number. By Cauchy–Schwarz and monotonicity under adding triangles,

\[
 E(T,B,W)\ge \frac{9|\Delta_{\rm selected}|^2}{|X|^2}
 \ge \frac{f^{12}}{4M^{6k}}
 \ge \frac{M^{30k}}{2^{14}(2k)^{108}M^{180}}.
\]

Let \(w=(3M)^{3k}\). We have \(r=|D|\le2w\), hence \(n=r^2+4r\le12w^2\). Also \(|X|\ge f\), since \(X^3\) contains the \(f^3\) ordered triples in one factor. In particular \(n\ge f^2\). Combining the bounds yields

\[
 \frac{E}{n^5}\ge
 \frac{1}{12^5\,2^{14}\,(2k)^{108}\,M^{180}\,3^{30k}}.
\]

Set \(M=2^k\) and let \(k\to\infty\). The bounds \(f^2\le n\le12(3M)^{6k}\) give \(\log n=6(\log 2)k^2+O(k)\). The logarithm of the displayed denominator is at most \((180\log 2+30\log 3)k+108\log(2k)+O(1)\), so it is \(O(\sqrt{\log n})\) as claimed. This determines the loss in the normalized **energy**, including both independent coordinate blocks and the square in each vertex degree.

## 4. Preserve all incidences in a real plane

On any finite set in \(\mathbb R^d\), a real linear map to \(\mathbb R^2\) can be chosen to preserve all distinct pairs and all noncollinear triples. For each distinct pair, forbid its difference from mapping to zero. For each noncollinear triple, forbid the vanishing of the determinant of the images of its two independent differences. Each excluded condition is a proper algebraic subset of the space of maps, and finitely many proper real algebraic subsets cannot cover that space. Linearity also preserves every original collinearity. Therefore every line count, witness, and noncollinearity condition used here persists exactly in the image. In particular the two witness lines cannot collapse to one, since a triple of their endpoints is genuinely noncollinear before the map.

## 5. Exact small instance

Use \(k=1\), \(M=2\), and the moment group containing \((1,1,2)\). Then \(X\) is the three permutations of \((6,3,3)\) and \(Y\) is the six permutations of \((5,4,3)\). After multiplying all six-dimensional coordinates by two, a deterministic integer projection takes \(z\) to

\[
 \Big(\sum_{i=0}^5 z_i 4096^i,\ \sum_{i=0}^5 z_i4096^{6i}\Big).
\]

Each signed minor of two difference vectors has magnitude at most \(2\cdot36^2<4095\). The planar determinant polynomial has its \((i,j)\) minor at the distinct exponent \(i+6j\). At the stated base a highest nonzero signed digit dominates all lower digits. Thus the projection preserves every noncollinear triple in this instance.

`python3 check_anchored_spheres.py` enumerates every pair of the projected points with integer line equations, every nonanchor certificate, every clean line and every potential nonanchor triangle. It finds 117 points, 36 anchors, 5,688 ordinary lines, 198 three-point lines and 84 four-point lines. The explicit ordinary-line injection accounts for 648 distinct lines. Exactly 18 four-point lines are clean. They give six noncollinear clean triangles and energy 36.

The same checker compares all 3,240 unordered core pairs to the formula for the sets \(I\). A second test uses \(k=M=2\) and a moment group of size \(f=2\). Independent choices in the two factors give 64 distinct ordered triples, with the required inner and outer squared radii for every edge. In this small nonsymmetric selection the 64 unordered triples are also distinct.

## 6. A uniform upper bound for the anchored Cartesian squares

This section concerns all the Cartesian squares in Section 1, even when their factor \(D\) comes from another construction. Write

\[
 \mathcal E_+(D)=|\{(a,b,c,d)\in D^4:a+b=c+d\}|.
\]

The exact comparison

\[
 \frac{E(T,B,W)}{n^5}\le \frac{\mathcal E_+(D)}{4r^3}
\]

follows from elementary counting. To see this, fix \(t\in\mathbb R\setminus\{0,1\}\). Let \(m_t\) count ordered pairs in \(D^2\) satisfying \((1-t)a+tb\in D\). Group these pairs by their sum, which has at most \(r\) values. Cauchy–Schwarz gives

\[
 m_t^2\le r\,\mathcal E_+((1-t)D,tD)\le r\,\mathcal E_+(D).
\]

In this formula the mixed energy counts representations of equal sums from the two indicated sets. It equals the scalar product of their difference-multiplicity functions. Another application of Cauchy–Schwarz bounds it by the geometric mean of their two separate additive energies, each exactly \(\mathcal E_+(D)\) because the dilations are nonzero.

For each four-element parameter set \(J\), let \(w_J\) count ordered pairs \((a,b)\) in \(D\) with \(a\ne b\) and \(I(a,b)=J\). Fixing any \(t\in J\setminus\{0,1\}\) gives \(w_J\le m_t\). The sets of ordered pairs for different \(J\) are disjoint, so \(\sum_J w_J\le r^2\). Section 1 now counts the number \(e\) of unordered clean edges of \(P\) exactly. Both coordinate pairs must have the same parameter set, and the two orientations represent the same edge. Hence

\[
 e=\tfrac12\sum_J w_J^2\le \tfrac12r^2\sqrt{r\,\mathcal E_+(D)}.
\]

For a fixed root vertex the opposite edge determines a triangle, so every degree is at most \(e\). There are \(r^2\) core vertices. Thus \(E\le r^2e^2\le r^7\mathcal E_+(D)/4\), and \(n^5\ge r^{10}\) completes the comparison.

The external mathematical input is the uniform qualitative statement that real sets capped at four points per line satisfy \(\mathcal E_+(D)=o(r^3)\). In the plane it follows from the high-energy rich-line theorem of Mansfield and Passant, Theorem 5.4. For a higher-dimensional factor, choose a planar projection preserving distinct pairs and noncollinear triples as in Section 4. The image still has at most four points on any line. Every additive quadruple in \(D\) remains one in the image, so the planar statement applies uniformly in the dimension. [Mansfield and Passant, *Combinatorica* 44, Theorem 5.4](https://doi.org/10.1007/s00493-023-00066-z)

There is also a direct derivation of this qualitative input from standard additive-combinatorial theorems. If \(\mathcal E_+(D)\ge\eta r^3\), Balog–Szemerédi–Gowers gives a subset \(A\) of size at least \(c(\eta)r\) and doubling \(|A+A|/|A|\le K(\eta)\). The torsion-free Freiman theorem puts \(A\) in a proper generalized arithmetic progression of rank \(d=d(K)\) and volume at most \(C(K)|A|\). For a longest coordinate of length \(L\), the progression is covered by at most \(C(K)|A|/L\) lines, each meeting \(A\) in at most four points. Consequently \(L\le4C(K)\) and \(|A|\le(4C(K))^d\). This bounds \(r\) in terms of \(\eta\), as required. The trivial singleton case and length-one coordinates can be discarded before selecting a nonzero direction.

It follows that \(E/n^5\to0\) for **every** family of these Cartesian squares of unbounded size, including the real lower-bound sequence in Sections 1–4. The lower and upper bounds together locate the difficulty with a fixed power saving even in this subclass. General H3 configurations need not be anchored Cartesian squares.

The same theorem gives a stronger ordinary-line count for the product family. For \(t\ne0,1\), let \(N_t\) count ordered pairs of **distinct** factor points with \(t\in I(a,b)\). The cap of four gives \(\sum_t N_t\le2r^2\), while the additive-energy comparison gives \(\max_t N_t=o(r^2)\). For an ordered core pair that changes both coordinates, a third core point requires a shared parameter \(t\ne0,1\). At most \(\sum_t N_t^2=o(r^4)\) ordered pairs have such a parameter. At most \(2r^3\) ordered pairs have a constant coordinate. Every core-pair line misses the anchors. Each ordinary line is counted twice by its two directions, and there are only \(\binom{n}{2}\) pairs in total. Thus \(L_2(T)=(1/2+o(1))n^2\), including on the real lower-bound sequence.

## 7. The same hypotheses fail over finite fields

For a field comparison, let \(U,V\) be vector spaces of dimension \(m\ge2\) over \(\mathbb F_4\), let \(s=4^m\), and identify \(\mathbb F_4\oplus U\oplus V\) linearly with \(\mathbb F_q\) for \(q=4^{2m+1}\). Embed \(z\mapsto(z,z^4)\) in \(\mathbb F_q^2\). An ambient secant through the images of distinct \(a,b\) meets the graph at parameters \(t\) satisfying \(t^4=t\), obtained by expanding \((a+t(b-a))^4\). These are exactly the four elements of \(\mathbb F_4\). No line has five graph points.

Take \(T\) to be the images of \(\{0,1\}\times U\times V\), with \(n=2s^2\). Within each of the two layers let \(B\) consist of the two coordinate axes. Thus \(|B|=4s-2\) and \(|B|^2<8n\). Every pair of points in opposite layers determines a line with exactly two points of \(T\), since the other two points of the full four-point line have first coordinate in \(\mathbb F_4\setminus\{0,1\}\). Within a layer all secants have four points. Thus \(L_2(T)=s^4\).

Let \(\omega^2+\omega+1=0\). Within the layer of a nonanchor \((u,v)\), the first witness line joins \((\omega u,0)\) and \((0,\omega^2 v)\), and the second joins \((\omega^2u,0)\) and \((0,\omega v)\). They give \((u,v)\) at parameters \(\omega,\omega^2\), respectively. The four endpoints are distinct, and the lines are distinct since a line from one axis to the other meets each axis only once.

A pair of nonanchors in the same layer gives a clean line exactly when its two \(U\) coordinates are linearly independent over \(\mathbb F_4\), as are its two \(V\) coordinates. If a coordinate is constant its witnesses are shared. If two unequal coordinates are proportional, some point on the four-line has that coordinate zero and belongs to an anchor axis. In the independent case the four coordinates on each projected line are in four different one-dimensional linear subspaces. Indeed proportionality of two affine combinations would, by independence and by summing their coefficients, force the proportionality constant to be 1, and then the parameters would be equal. All four witness sets on the line are consequently disjoint.

Every nonanchor has \((s-4)^2\) clean neighbors in its own layer. For a neighbor \(q\) of the chosen root \(p\), their common clean neighbors number \((s-7)^2\), since two distinct one-dimensional subspaces of a factor contain seven elements in total. Exactly two common neighbors are collinear with \(p,q\). Accounting for the two possible orders of the remaining vertices gives

\[
 d_\Delta(p)=\tfrac12(s-4)^2((s-7)^2-2),\quad
 E=2(s-1)^2d_\Delta(p)^2,\qquad E/n^5\longrightarrow 1/64.
\]

Consequently the otherwise identical finite-field claim fails for \(C=8\) and any integer \(c\ge25\), regardless of \(K,N\). This comparison cannot refute the registered claim over \(\mathbb R\).
