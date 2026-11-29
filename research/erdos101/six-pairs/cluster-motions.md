# Four-point lines in geometric blow-ups

Write \(q(S)\) for the number of four-point lines in a finite real point set with at most four points on any line. Suppose marks are grouped into fibers over a finite set of distinct base points, called tags, also with at most four on a line. Denote the fiber at \(p\) by \(S_p\), its size by \(w_p\), and the union of fibers of size at most \(K\) by \(S_{\le K}\). An escaping line uses more than one fiber.

For a linear projective quotient, or a generic affine-linear motion away from the tags, one has the uniform decomposition

\[
 q(S)=q(S_{\le K})+\sum_{w_p>K}q(S_p)
       +O\!\left(\frac{|S|^2}{(\log K)^{1/300}}\right)
 \qquad(K\text{ sufficiently large}).                                      \tag{1}
\]

It holds after any deletion of marks with the resulting fiber sizes. For rational motions of any fixed degree \(D\), even with separate denominators for each mark, the same decomposition holds with an error \(o_{D,K\to\infty}(|S|^2)+o_{D,|S|\to\infty}(|S|^2)\). Thus the extremal consequence below holds for all these motions. The estimates use different information from a moving line: its Taylor coefficients at the base time, and the times when two of its mark trajectories meet.

## A projective quotient

Let a linear map of real vector spaces induce a projective map \(\pi\) defined on all marks, with the indicated set of tags as its image. A line either maps to a point or projectively isomorphically onto a line. Thus an escaping four-line uses four distinct tags on a base four-line. For each tag choose a nonzero representative \(z_p\). Normalize each marked representative \(x\) in its fiber by \(\pi x=z_p\), writing \(\pi\) also for the linear map.

Fix a base four-line with four fibers of total size \(m\). On any three of its tags write \(z_3=a z_1+b z_2\), where \(ab\ne0\). On each lifting line its corresponding representatives satisfy \(x_3=a x_1+b x_2\), because the coefficients are uniquely determined after projection. There is a pool of at most \(m\) representatives for these three roles, including their fixed role scalings. If the ambient dimension exceeds two projectively, first choose a linear projection to the plane preserving all distinct marks and all noncollinear triples. The vector identities survive and the projected vectors remain nonzero. The homogeneous-pool estimate bounds these lines by \(O(m^2/(\log m)^{1/150})\), uniformly in the tag locations and coefficients. [Homogeneous-pool bound and proof](projective-lift-bypass.md)

Sort the four sizes as \(a_1\le a_2\le a_3\le a_4\). There are always at most \(a_1a_2\) lifting lines, since an actual pair of marks determines a single line. If \(a_1<\varepsilon a_4\), this is at most \(\varepsilon a_3a_4\). Otherwise \(m^2\le16a_3a_4/\varepsilon\). On base lines with \(a_4>K\), the sum of the weights \(a_3a_4\) is at most \(|S|^2/2\): the two tags contributing each product determine their base line. Taking \(\varepsilon=(\log K)^{-1/300}\) proves (1). This accounting permits arbitrarily unequal fiber sizes and arbitrarily many tags.

## Affine-linear motions of the plane

For each mark at tag \(p\), take a trajectory \(X(t)=p+t v\) in \(\mathbb R^2\), with an independent choice of velocity for each mark. Take a generic nonzero real specialization where the marks are distinct and the cap holds. Here generic excludes the finitely many isolated collisions and determinant zeros, so a collinearity at the chosen time holds identically in \(t\). Equivalently, one can count any specified family of persistent lines at a specialization preserving distinctness and the cap, using inherited counts of that family in (1).

Every escaping persistent line limits to the line \(L\) through its distinct base tags. In affine axes with \(L=\{y=0\}\) its marks have normal coordinates \(t b_i\). If they are not all equal, affine division coefficients on the moving line are determined by these \(b_i\) and are constant in \(t\). When all four tags are distinct, setting \(t=0\) gives precisely the base division coefficients. The physical marked points on these lines satisfy the same one-pool bound as before, by adjoining a last homogeneous coordinate of one. If a tag repeats, the two distinct points in that fiber have fixed difference direction. Since the moving line also contains a point from a different tag, that direction is parallel to \(L\).

It remains to count lines parallel to their base line. For a fixed \(L\), the distinct such lines at the chosen time are disjoint in the affine plane. Each escaping line contains a mark outside the largest fiber on \(L\). If that largest fiber has size \(w_p>K\), their count is at most

\[
                  \sum_{q\in L,\ q\ne p}w_q
                  \le K^{-1}\sum_{q\in L,\ q\ne p}w_pw_q.
\]

Only occupied tags enter the sums. Summing over base lines costs \(O(|S|^2/K)\), since two distinct tags determine their line. Adding the preceding fixed-division estimate proves (1).

## What (1) gives for an extremal sequence

Let \(\alpha=\limsup_{n\to\infty}\max_{|S|=n}q(S)/n^2\), with the maximum over real cap-four plane sets. Suppose \(\alpha>0\) and \(q(S_j)=(\alpha+o(1))n_j^2\), with \(n_j\to\infty\). The same upper extremal bound applies to sets in higher dimension by generic projection. For a projective quotient or a motion of any fixed rational degree, choose *any* thresholds \(K_j\to\infty\). Write \(p_j=|S_{\le K_j}|/n_j\) and \(a_{qj}=w_q/n_j\) for the heavy fibers. The definition of limsup gives \(q(S_q)\le(\alpha+o(1))w_q^2\) uniformly for \(w_q>K_j\). The light union satisfies the same normalized estimate with an additive \(o(n_j^2)\), also when its size stays bounded. Consequently

\[
       1-o(1)\le p_j^2+\sum_{w_q>K_j}a_{qj}^2
                    \le \max\bigl(\{p_j\}\cup\{a_{qj}:w_q>K_j\}\bigr).
\]

Along a subsequence on which the largest fiber stays below \((1-c)n_j\) for some \(c>0\), almost all marks must therefore lie in fibers of size at most \(K_j\), for every diverging threshold. Equivalently, the size of the fiber of a uniformly sampled mark is tight along that subsequence. This dichotomy requires an actual quotient or an incidence-preserving motion of the stated kind. A planar configuration has no automatic nontrivial quotient of this kind. [Planarity-forcing construction](https://github.com/kaleidoKurt/open-math-agents/blob/9c3ea764552e2f6b399b13fb9a7b480ccdab5d9f/research/erdos101/six-copy-planar-forcing.md)

## Rational motions of bounded degree

Let the two affine coordinates of each trajectory be real rational functions of \(t\), with numerator and denominator degrees at most \(D\), regular at zero. Use the same generic-specialization convention. On an escaping line let \(k\) be its number of distinct tags. The possible multiplicity patterns are \(1+1+1+1\), \(2+1+1\), \(2+2\), and \(3+1\).

**Finite-jet estimate.** Fix the base line, distinct tags on it, and one of the first three patterns. If the allowed fiber pools have total size \(M\), uniformly \(o_D(M^2)\) original lines realize the pattern, as \(M\to\infty\). The estimate persists inside any one class obtained by fixing an initial segment of Taylor coefficients of the moving line. A Taylor coefficient here is taken at zero.

Take affine axes with the base line \(y=0\) and write \(\xi_i\) for the distinct base abscissas. Each moving line has an equation \(y=A(t)x+B(t)\) regular at zero, with \(A(0)=B(0)=0\). Compute it from two trajectories with distinct tags. In the new axes each coordinate has rational degree at most \(2D\), so \(A\) has degree at most \(8D\) and \(B\) at most \(12D\). Equal Taylor coefficients through order \(J=24D\) force two such rational functions to be identical: the numerator of their difference has degree at most \(24D\). A complete prefix of both coefficients therefore specifies just one physical carrier.

Induct backwards on the remaining number of coefficients. The induction bound is uniform in the fixed prefix, the fibers, their marks, and the original incidence family. At the next order \(s\ge1\), let \(A_h\) denote the already fixed coefficients and give a trajectory in tag \(i\) the scalar

\[
                 z=[t^s]\left(y(t)-\sum_{h<s}A_h t^h x(t)\right).
\]

For a line with next coefficients \((a,b)=(A_s,B_s)\), all its marks satisfy \(z=a\xi_i+b\). For each tag, partition its current pool by \(z\). A child prefix \((a,b)\) uses a single cell in each tag. Two cells in distinct tags specify at most one child because the \(\xi_i\) are distinct. In particular the sum of the products of the two largest cell sizes over the nonempty children is at most \(M^2/2\). Restrict attention to children with enough marks in every tag for the required pattern.

First take children in which all cells have size at most a fixed \(K\). If \(k\ge3\), designate three distinct tags. Choose one representative uniformly in each small cell of those tags, and choose one mark at each designated tag on every counted original line. Each triple survives with probability at least \(K^{-3}\). Its three scalar labels satisfy one fixed affine division identity determined solely by their three \(\xi_i\). After fixed nonzero rescalings, these give injective additive labels on the surviving original triples. The group-table and fourth-mark theorems imply that the original count in the small children is \(o_K(M^2)\), uniformly. For \(2+2\), each such line uses a pair in one small cell of the first tag. There are at most \(KM/2\) such pairs in total. [Original-triple group table](group-table-capture.md) · [Exterior fourth mark](fourth-on-cubic.md)

For the other children, denote the smallest and largest cell sizes by \(a_1,a_k\), with \(a_k>K\). If \(k\ge3\) and \(a_1<\varepsilon a_k\), each line uses a pair from the two smallest distinct tags, so its child count is at most \(\varepsilon a_{k-1}a_k\). For \(2+2\) the smaller tag itself supplies a pair, yielding the same bound when \(a_1<\varepsilon a_2\). For the comparable children, the square of their total pool size is at most \(16a_{k-1}a_k/\varepsilon\). The induction hypothesis bounds their total count by \(o_{K\to\infty}(1)M^2/\varepsilon\), with the little-oh uniform over all children. Given a desired error, first choose \(\varepsilon\), then \(K\), and finally \(M\). This proves the induction. It uses distinct actual carriers at the physical specialization for all pair budgets. Subsets of a cell may lose their fourth marks only if one changes the original family; throughout the induction each child keeps all four marked positions on every line assigned to it.

At the initial level, apply the same smallest/largest estimate and the finite-jet estimate to each eligible pattern using a fiber of size greater than \(K\). There are at most four tags on a base line and hence only constantly many patterns per line. Each pair of different tags determines that line. The total of these escaping lines, over all patterns except \(3+1\), is \(o_{D,K\to\infty}(|S|^2)\), meaning a degree-dependent fraction tending to zero with \(K\) at fixed \(D\). Independently, every line repeating a tag can be charged to a pair of marks in one fiber, with no pair used twice. Thus for any sequence with \(\max_p w_p=o(|S|)\) and with \(|S_{\le K}|/|S|\to0\) for each fixed \(K\), the total number of four-point lines is \(o_D(|S|^2)\). This includes four-point lines contained in heavy fibers, which also use an internal pair.

The affine-linear dichotomy itself fails for quadratic motions. For \(i=0,1,2,3\), take \((i+i^2t,\ t(i+i^2t))\). These four points stay on \(y=tx\). Their base carrier is horizontal, and the ratio \((1+t)/(3+9t)\) of their first gap to their full extent varies with \(t\).

## Repeated tags in affine polynomial motions of any fixed degree

**Proposition.** Suppose the affine point coordinates are polynomials of degree at most \(D\). Uniformly in the coefficients, only \(o_D(n^2)\) escaping four-lines at a generic physical specialization repeat a tag, for \(n=|S|\). No collinearity restriction on the set of tags is needed for this proposition. Combining it with the finite-jet estimate for four distinct tags gives the qualitative form of (1) for all polynomial motions over a cap-four template.

Treat both coordinate polynomials as homogeneous binary forms of the same degree \(D\) by homogenizing with the time coordinate. At finite times record the ordinary value of the trajectory. At infinity record its pair of degree-\(D\) leading coefficients, allowing zeros. Two distinct trajectories coincide at at most \(D\) complex projective times with these conventions, since at least one of their two difference forms is nonzero. A collision event records both its time and the common value, using this fixed trivialization at infinity.

First consider an arbitrary dense collection of *distinct physical original lines* on which a pair of their mark trajectories meet at an event incident with at most \(\eta n\) trajectories. We show that for every fixed density \(\delta>0\), a sufficiently small \(\eta=\eta(D,\delta)>0\) rules this out for large \(n\). Select an ordered witnessing pair and one such event per line. The resulting ordered pairs are distinct by physical line uniqueness. In the bipartite graph of source and target copies of the marks, discard all records incident with a vertex of original degree below \(\theta n\), for \(0<2\theta<\delta/2\). This discards at most \(2\theta n^2\) records. The sampling below uses all original neighbors of every vertex retained.

Draw \(s\) independent uniform marks, with replacement, from the source role. For a target of original degree at least \(\theta n\), the probability of seeing fewer than \(\theta s/2\) neighbors is at most \(\exp(-\theta s/8)\). Two samples match this target at the same chosen event with probability at most \(\eta\): if the event multiplicities among its neighbors are \(m_j\), then \(\sum m_j^2/n^2\le\eta\sum m_j/n\le\eta\). Except with additional probability at most \(\binom{s}{2}\eta\), all the witnessed events are distinct, and hence occur at distinct times along the target trajectory. At most one of these times is infinity.

There is a nonzero real polynomial \(G(t,x,y)\) of total degree \(b=O_D(\sqrt{s}+1)\) vanishing identically on all \(s\) sampled trajectories. The space of such ambient polynomials has dimension \(\binom{b+3}{3}\), while restriction to one trajectory has degree at most \(\max(1,D)b\) and imposes at most \(\max(1,D)b+1\) homogeneous linear equations. Choose \(s\) sufficiently large in terms of \(D,\delta\) that \(\theta s/2-1>\max(1,D)b\) and \(\exp(-\theta s/8)\) is suitably small. Then choose \(\eta\) sufficiently small for this \(s\). For each successful target, the restriction of \(G\) has more distinct complex finite roots than its degree, so that whole trajectory lies on the surface. Remove from \(G\) all factors \(t-t_*\), where \(t_*\) is the physical time. This preserves vanishing on the captured trajectories and makes the physical slice \(G(t_*,x,y)\) a nonzero plane polynomial.

The same sampling from the target role gives a second surface for the sources. Some realization of the two samples leaves fewer than \(\delta n/4\) rich endpoints in total outside the two appropriate surfaces, by the expectation bound above. Each lost endpoint costs at most \(n\) records. Thus a positive fraction of the original lines have two distinct physical marks on one fixed curve, the union of the two physical slices of bounded degree. This contradicts the bounded-degree two-mark estimate. [Two marks on a prescribed curve](https://github.com/kaleidoKurt/open-math-agents/blob/9c3ea764552e2f6b399b13fb9a7b480ccdab5d9f/research/erdos101/bounded-degree-secants.md)

Return to the escaping repeated-tag lines. If there were at least \(\delta n^2\), choose \(\eta(D,\delta/2)\) as above. Fewer than \(\delta n^2/2\) of these lines have *any* pair meeting at an event of multiplicity at most \(\eta n\). The remaining lines have only popular pair collisions. The total number of popular events is \(O_D(\eta^{-2})\) by the bound of \(D\) times per pair. Let \(\mathcal T\) be their finite set of times.

On a persistent line, the vector differences of its four polynomial trajectories are parallel identically. Divide one nonzero homogeneous difference by the greatest common divisor of its two entries to give a primitive binary vector \(v\). Every difference on that same line is \(h_{ij}v\) for a nonzero homogeneous form \(h_{ij}\), by unique factorization. All \(h_{ij}\) have the same degree \(k=D-\deg v\). Their roots are precisely the collision times for that pair, because the two entries of \(v\) have no common projective zero. For the retained lines these roots lie in \(\mathcal T\). Up to a nonzero scalar, all possible \(h_{ij}\) are drawn from a finite list depending in size only on \(D,\eta\), by counting multiplicities of roots on \(\mathbb P^1(\mathbb C)\).

Choose marks \(i,j\) with the same tag and \(r\) with a different tag. Then \(h_{ij}(0)=0\) and \(h_{ir}(0)\ne0\). Their projective classes as forms are different. In the identity \(h_{ij}+h_{jr}=h_{ir}\), using consistent signs for differences, the three scalar coefficients of chosen list representatives are determined up to one common scalar. This follows from the linear independence of two nonproportional forms. Evaluation at \(t_*\) therefore puts the actual affine division ratio of the physical triple \(i,j,r\) in a menu of bounded size. All three marks are distinct at \(t_*\). The homogeneous-pool estimate for a finite menu rules out the remaining positive density of original lines, proving the proposition. [Finite menus of affine division ratios](projective-lift-bypass.md)

The finite-menu conclusion for affine ratios uses affine polynomial sections of the same degree. For individual denominators, homogeneous minors give the following replacement.

## Three equal tags and one exterior tag for rational motions

**Proposition.** For fixed \(D\), the number of original persistent four-lines with tag pattern \(3+1\) is \(o_D(n^2)\) for rational motions of degree at most \(D\). This assertion imposes no cap on the tags. Together with the first three patterns over a cap-four base, it proves the full qualitative decomposition stated above.

Choose an ordered representative of each trajectory as a triple \(P_i(T)\) of homogeneous binary forms of a common degree within that triple, with no common projective root. This is obtained by clearing the two affine denominators, homogenizing, and dividing out all common factors. The degree is at most \(2D\). Fix a vector representing each tag and normalize each \(P_i\) by a real constant so that \(P_i(0)\) is that same vector for all marks at its tag. We use the time representative \((1,t)\) at finite times. A persistent line similarly has a primitive homogeneous triple of dual coordinates \(L(T)\), obtained from the cross product of trajectories with distinct tags. In particular \(L(0)\ne0\). For every distinct pair on the line there is a nonzero binary form \(e_{ij}\) of degree at most \(4D\) satisfying

\[
                          P_i\mathbin{\times}P_j=e_{ij} L.
\]

The roots of \(e_{ij}\) are exactly the times of projective collision of those two trajectories. This includes complex projective times and singular affine-chart values of the original coordinate functions.

The preceding sampling argument for nonpopular events also works for these collisions. There are finitely many collision events: a nonidentical pair has a nonzero minor of degree at most \(4D\). Choose a real affine spatial chart containing all their complex projective intersection points and all physical marks. A real chart exists because each point forbids a proper real linear set of denominators. Choose a real time chart containing every collision time and the physical time. In these charts restriction of a degree-\(b\) polynomial in \((t,x,y)\) to a trajectory has, after clearing denominators, numerator degree \(O_D(b)\). At the collision points the denominators are nonzero. The same interpolation and sampling estimates therefore apply. For any fixed putative positive density, discard a smaller positive fraction of the original lines so that on every remaining line all collisions of its six pairs take place in a common set of \(O_{D,\delta}(1)\) times. Return to the original charts for the homogeneous identities. The shapes of all remaining \(e_{ij}\), up to nonzero scalars, belong to a menu of size bounded only by \(D,\delta\).

On every retained line assign roles \(1,2,3\) to the three marks sharing a tag, and role \(4\) to the exterior mark. By a random coloring of all physical marks, make the four pools disjoint at a constant loss. For \(i=1,2,3\), the form \(e_{i4}\) is nonzero at zero. Pigeonhole the three shapes across the original lines, and normalize the common role forms \(f_i\) by \(f_i(0)=1\). On a given line, \(P_i(0)\times P_4(0)\) is the same nonzero vector for all three inner roles. Hence on this line \(e_{i4}=c f_i\) for one common nonzero scalar \(c\), which may vary from line to line.

At the physical time \(t_*\) assign to each inner mark in role \(i\) the affine vector \(U_i=P_i(t_*)/f_i(t_*)\). The denominators are nonzero because the physical marks on each carrier are distinct. The vectors \(U_i\times P_4(t_*)\) are identical on the carrier. Consequently its three distinct inner vectors lie on an affine line with direction \([P_4(t_*)]\). The finite affine set of these inner vectors is cap-four, since the vectors project to distinct physical marks and an affine line projects into a projective line or point. The set of directions is a subset of the original cap-four physical marks. Distinct original carriers give distinct affine lines because each such affine line projects into its unique physical carrier. The cap-four direction theorem for affine triples excludes a positive quadratic number of these lines. [Affine triples with a cap-four direction set](direction-triangles.md)

## A direct calculation for quadratic motions in one direction

For the \(3+1\) pattern, one can see the obstruction explicitly when the tripled tag \(p\) and its base line \(L\) are fixed and all trajectories are affine polynomials of degree at most two. There are uniformly \(o(M^2)\) such lines, where \(M\) is the total number of marks at the tags on \(L\).

Put \(p=(0,0)\) and \(L=\{y=0\}\). The parallel carriers are disjoint and account for at most \(M\) lines. On a nonparallel persistent carrier the three inner marks have the same first normal coefficient \(c\). Indeed, its slope at zero is zero and the differences of inner abscissas vanish at zero, so their ordinate differences vanish to order at least two. Write an inner trajectory as \((t a+t^2b,\ tc+t^2d)\) and an exterior trajectory as \((s+tA+t^2B,\ tC+t^2D')\), with \(s\ne0\). If the number of carriers were at least \(\delta M^2\), the \(c\)-cells of size below \(\varepsilon M\) could account for only \(\varepsilon M^2/2\) of them, by charging an inner pair. Some one value of \(c\) therefore retains a positive density depending only on \(\delta\).

On such a carrier two distinct inner marks must have different \(a\)'s. If they were equal, the first nonzero abscissa difference would be of order at least two, so either the two points coincide, the line is vertical, or the slope is constant. Only the horizontal constant slope could tend to the base slope. For distinct \(a\)'s, their differences express the slope as \(tk/(1+t\ell)\), with \(k\ne0\). Comparing the equation for an inner and an exterior point gives

\[
     k=(C-c)/s,\qquad d=D'+k(a-A)+\ell k s,\qquad
     b=B+\ell(a-A)+s\ell^2.
\]

Eliminating \(\ell\) shows that every participating inner coefficient triple \((a,b,d)\) lies on the quadric graph of its exterior mark \(r\),

\[
                  Q_r:\quad k^2s(b-B)=(d-D')(d-D'-k(a-A)).
\]

These graphs are irreducible and pairwise distinct at fixed \(c\). In the expression \(b=F_r(a,d)\), the coefficients of \(d^2,ad\) recover \(k,s\), those of \(a,d\) recover \(D',A\), and the constant recovers \(B\). Finally \(C=c+ks\). Distinct exterior trajectories thus give distinct \(F_r\). The intersection of two graphs projects to the nonzero equation \(F_r-F_{r'}=0\) in \((a,d)\), of degree at most two. At the fixed physical time, the evaluation map of the first graph into the physical plane has degree at most two in \((a,d)\). Its image of this intersection is contained in a plane curve of uniformly bounded degree. For a nonconstant image of an irreducible component this follows by intersecting with the inverse image of a generic line and applying Bézout. Constant images are single points and can each be covered by a line.

To retain triples on this bounded-degree locus, discard lines using an inner mark incident with fewer than \(\theta M\) of the chosen lines, where \(\theta\) is sufficiently small in terms of their density. This costs at most \(\theta M^2\) lines. Each remaining inner mark was paired in the family before this deletion with at least \(\theta M\) distinct exterior marks. Choose a bounded number of exterior marks uniformly at random with replacement. The probability that a given rich inner mark meets fewer than two *distinct* selected neighbors can be made arbitrarily small in terms of \(\theta\), by splitting its neighbors into two disjoint sets of size at least \(\theta M/3\). Some choice leaves fewer than a prescribed small multiple of \(M\) uncovered inner marks. Deleting their lines costs at most that multiple of \(M^2\). All three inner marks of each retained original four-line now lie in the union of the physical images of the pairwise intersections of the selected quadric graphs. This union has degree bounded in terms of the original density. The bounded-degree secant estimate already rules out a positive density of lines with two marks on this union. [Prescribed-curve secant bound](https://github.com/kaleidoKurt/open-math-agents/blob/72ef81cda24748e9fc41bcc723e4321ef3014522/research/erdos101/bounded-degree-secants.md)

For rational motions the Taylor induction alone has a specific difficulty at two tags with multiplicities \(3+1\). A child can have one large cell at the tripled tag and one small cell at the singleton tag. The projective collision argument supplies the missing bound in this case. No projective quotient, bounded-degree motion, or such tag partition is assumed in Erdős 101 itself.
