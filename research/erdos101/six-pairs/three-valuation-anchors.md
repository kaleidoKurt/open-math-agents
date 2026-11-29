# Simultaneous unit gains at three nonarchimedean places

Let \(S\) be \(n\) real planar marks with at most four on a line, and let \(\mathcal L\) be \(M=\delta n^2\) distinct four-point lines. Let \(F\subseteq\mathbb R\) contain the coordinates in a fixed affine chart. For \(1\le r\le3\), prescribe \(r\) nonarchimedean valuations of \(F\). There is one global projective chart for each valuation and a family of at least

\[
                  \frac{\delta^{\,r+1}}{2(2r)^r}\,n^2
\]

original carriers with the following property. Each carrier has one common exterior mark \(d\) and two other marks \(p,q\) such that the gain from \(p\) to \(q\) has valuation zero in every one of the corresponding charts. The three chosen marks may vary by line, but the charts are fixed across the retained family. For \(r\le2\) one may prescribe the three eligible marks on each original line in advance. The fourth mark permits the third place.

Consequently, if the full group of cycle gains is rational and has multiplicative rank at most three, then

\[
                M=O\!\left(n^2\exp[-c(\log(2n))^{1/7}]\right).
\]

The normalization theorem itself makes no assumption about the cycle group or the number of intrinsic cross-ratios. The argument also applies when up to three valuations separate the full cycle group modulo signs over another real field.

## Projective charts from one scalar anchor

Choose an affine coordinate \(x\) that separates all the marks, with coefficients in \(F\). On a collinear triple of distinct marks put

\[
          g_d(p,q)=\frac{x_p-x_d}{x_q-x_d}.
\]

Reversing \(p,q\) inverts this signed real number. For \(a\in F\) different from every \(x_p\), change the planar chart to denominator \(x-a\), taking \(x'=1/(x-a)\) as one of its coordinates. In coordinates \((x,y)\) an invertible projectivity gives \((x',y')=(1/(x-a),y/(x-a))\). The exact formula is

\[
   g^{(a)}_d(p,q)
       =g_d(p,q)\frac{x_q-a}{x_p-a}
       =\frac{(x_p-x_d)(x_q-a)}{(x_q-x_d)(x_p-a)}.                 \tag{1}
\]

The extra factors cancel around any oriented cycle. Different valuations may use different \(a\)'s.

For a nontrivial valuation \(v\), choose \(b\in F^\times\) with \(v(b)\) larger than every \(v(x_p-x_q)\) for \(p\ne q\). This is possible in its ordered value group since only finitely many differences occur. Given an anchor mark \(s\), use \(a=x_s+b\). This avoids every mark and leaves \(v(x_p-a)=v(x_p-x_s)\) for \(p\ne s\). At \(p=s\) the new valuation is \(v(b)\). A trivial valuation can use the original chart. Another convention is to send \(x_s\) itself to infinity and omit carriers through the sampled anchors, at a cost of at most \(rn\) carriers.

## The finite valuation tree

Use the tree on the \(n\) leaves \(x_p\) given by their nested valuation balls. More explicitly, take the nonempty classes of \(v(x-y)\ge h\) at the finitely many separation levels \(h\), together with the full set and all singletons. Connect each class to its smallest strict containing class. Suppressing degree-two vertices preserves the unrooted branch structure used below.

For three leaves \(p,q,d\), their median \(m\) is the unique common vertex of their three pairwise paths. Deleting \(m\) gives distinct branches for \(p,q,d\). Write \(a_p,a_q,a_d\) for their numbers of leaves, and \(b_0\) for the total in all other branches. At least \(a_d+b_0\) choices of the anchor \(s\) give \(v(g^{(a)}_d(p,q))=0\).

To verify this, take \(s\) in the \(d\)-branch or in a fourth branch. For \(s\ne d\) the reduced four-leaf tree either has split \(pq\mid ds\) or a single central vertex. In each case the cross terms have equal valuations,

\[
       v(x_p-x_d)+v(x_q-x_s)=v(x_q-x_d)+v(x_p-x_s).
\]

One can see the equality directly on the ball tree. The valuation of a difference is the level of the least common ancestor. Give successive levels their ordered-group differences as edge lengths and extend the leaves to a common height. Each of the two cross pairings traverses the central path equally many times and uses the same four terminal paths. This gives the displayed equality, also at a four-way branch. If \(s=d\), the perturbation gives \(v(x_p-a)=v(x_p-x_d)\) and \(v(x_q-a)=v(x_q-x_d)\) directly. Equation (1) now proves the stated count.

Fix \(0<\epsilon<1/4\). Say that \(d\) is available for the triple at this place when \(a_d+b_0\ge\epsilon n\). Root the finite tree at a leaf-mass centroid, a vertex for which every branch has at most \(n/2\) leaves. Such a vertex exists by moving towards any branch containing more than half the leaves. Every side of an edge containing fewer than \(2\epsilon n\) leaves is a descendant subtree in this rooting. Its leaf set is contained in a maximal such subtree. The maximal sets are disjoint, so they contain, in total, at most \(\epsilon n^2\) unordered pairs of leaves. Discard any carrier containing one of these pairs. Each pair determines at most one original line, giving at most \(\epsilon n^2\) discarded lines per place.

Every remaining triple has at least two available exterior roles. If two roles \(i,j\) were unavailable, the complement of the third role's branch would have fewer than \(2\epsilon n\) leaves, since \(a_i+b_0<\epsilon n\) and \(a_j+b_0<\epsilon n\). This complement is the small side of the first edge from the median toward the third role. It contains \(i,j\), contrary to retention. Thus two places have a common available role on any prescribed triple.

## The fourth mark and the third place

Discard the small-subtree pairs at all \(r\) places. Focus on four marks of one remaining carrier. A veto is an unavailable exterior role on a specified triple. At one place there is at most one veto per triple. If at some place one triple has no veto, the two other places exclude at most two of its three roles, so the triple has a common available role. It suffices to consider a place giving exactly one veto on each of the four triples.

If the four leaves have one common branch vertex, let \(a_i\) be the mass in the branch of leaf \(i\) and \(b_0\) the mass elsewhere. In the triple omitting \(j\), role \(i\ne j\) is vetoed exactly when \(a_i+a_j+b_0<\epsilon n\). Exactly one veto on each triple would make the graph of these unordered pairs a perfect matching on four vertices. This is impossible. If two disjoint pairs have sums below the threshold, the smaller endpoint of each pair forms a third pair whose sum is still below the threshold.

Otherwise label the binary split \(12\mid34\). Triples \(123\) and \(124\) have the same median. The branch toward \(3,4\) contains a pair and has at least \(2\epsilon n\) leaves by the pruning rule. Hence the unique veto in these two triples is the same one of \(1,2\). The identical argument at the other end of the split gives a fixed one of \(3,4\) as the veto in \(134\) and \(234\). This is precisely the middle-element map of a linear order on the four marks. At the first end put its unvetoed leaf first and its vetoed leaf second. At the other end put its vetoed leaf third and its unvetoed leaf fourth.

Three linear orders on four labels cannot put three different labels in the middle of every triple. Relabel the first order as \(1234\). Of the twelve orders up to reversal, precisely \(2143\) and \(2413\) share no triple middle with \(1234\). These two both give middle \(4\) on \(\{2,3,4\}\). The accompanying exact enumeration checks the list. Therefore, even if all three places have complete veto patterns, some triple has a role vetoed by none of them.

Choose such a flag \((p,q;d)\) on each remaining carrier before sampling the anchors. Draw one uniform mark independently for each place. The probability that the line passes every valuation test is at least \(\epsilon^r\). Some fixed tuple of anchors therefore retains at least \((\delta-r\epsilon)\epsilon^r n^2\) original lines. Taking \(\epsilon=\delta/(2r)\) gives the stated bound. For the one-place case either of the two available roles on a prescribed triple suffices.

## When zero valuations give real scalar lifts

The full gain graph has the physical marks as vertices. For each pair on a chosen four-line allow either of its two other marks as \(d\). Define \(\Gamma\subseteq F^\times\) to be the group generated by products on all oriented closed walks in this multigraph. This includes the two-edge walks that use both exterior choices for one pair. It is finitely generated, since the graph and its set of edge labels are finite. Formula (1) makes \(\Gamma\) invariant under these chart normalizations.

The selected graph retains only one pair and one exterior per surviving original carrier. Its cycle products belong to \(\Gamma\). At each place, evaluate a selected cycle in that place's own chart. Its edges all have valuation zero and its product equals the cycle product in the original chart. Thus the selected cycle group lies in \(\Gamma\cap\bigcap_i\ker v_i\). The individual edge gains in the original chart may have nonzero valuations.

If the common kernel in \(\Gamma\) is contained in \(\{\pm1\}\), every selected cycle has absolute product one. In each connected component fix a root and define \(w_p>0\) by multiplying the absolute gains along any path to \(p\). This is independent of the path and gives \(w_q/w_p=|g_d(p,q)|\). Allow the two homogeneous lifts \(\pm w_p\hat p\) per mark, where \(\hat p=(p,1)\). For each selected edge choose endpoint signs to give the signed ratio \(g_d(p,q)\). The difference of the two lifted points then has direction \([\hat d]\), by (1) in its original weighting form \(w'_p(x_p-x_d)=w'_q(x_q-x_d)\). The two-lift direction bound applies to these original carriers. [Two-lift quantitative estimate](two-lift-directions.md)

Writing \(s=(\log(2n))^{1/7}\), the retained count is at most \(Cn^2e^{-c_0s}\). Comparing with the anchor lower bound shows \(\delta\le C_r e^{-c_0s/(r+1)}\). An upper bound for the full group is a sufficient hypothesis. For a particular selection it would suffice to check the kernel condition on its actual cycle subgroup.

If \(\Gamma\subseteq\mathbb Q^\times\) has rank \(r\le3\), the usual prime valuation vectors of finitely many generators have rank \(r\) over \(\mathbb Q\) modulo sign. Some \(r\) prime coordinates are linearly independent on this span, so the corresponding valuation map is injective modulo \(\{\pm1\}\). These valuations extend to the coordinate field even if only the cycle products are known to be rational. Indeed a valuation ring of \(F\) dominating \(\mathbb Z_{(p)}\) exists. Its restriction to \(\mathbb Q\) is \(\mathbb Z_{(p)}\), since \(p\) is a nonunit and every rational prime other than \(p\) is a unit there. This realizes the required prime valuation up to its embedding of value groups. Rank zero already gives signed consistency with no places. [Valuation-ring domination, Stacks Project, Lemma 10.50.2](https://stacks.math.columbia.edu/tag/00IA)

## A four-place obstruction to the local anchor statement

On four marks it is possible that every choice of a triple and exterior has just one successful marked anchor at one of four places. This holds even after the small-subtree pair pruning and for arbitrarily large ambient \(n\).

Take the following four orders:

\[
                   1234,\qquad 1324,\qquad 2143,\qquad 2413 .
\]

Every element of every three-label subset is its middle in at least one order. Extend each order by putting \(h\) additional labels before the quartet and another \(h\) after it. At the four primes \(\ell=2,3,5,7\), denote the corresponding distinct ranks by \(e_\ell(i)\) and set \(x_i=\prod_\ell \ell^{e_\ell(i)}\). These positive rational coordinates have precisely the prescribed valuation orders. The four target marks can be made collinear in a real cap-four plane set with these abscissas. Put them on \(y=0\), then choose each other rational ordinate outside the finitely many prohibited intersections with previously spanned lines.

For any target triple and any chosen exterior \(d\), choose a prime at which \(d\) is its middle. Reverse the names of the other two as needed so that \(v(x_p)<v(x_d)<v(x_q)\). For any chart parameter \(a\), neutrality requires \(v(a)=v(x_d)\). Indeed \(v(x_p-x_d)=v(x_p)\), \(v(x_q-x_d)=v(x_d)\), and evaluating (1) for \(v(a)\) below or above \(v(x_d)\) gives a nonzero result. Ties \(v(a)=v(x_p)\) or \(v(x_q)\) only increase the discrepancy. For anchors \(a=x_s+b\) take \(v(b)\) greater than every \(v(x_i)\), as well as all pair separation levels. Then \(v(a)=v(x_s)\), so only \(s=d\) works at this prime. Its success probability is \(1/(2h+4)\).

The valuation tree here is a path with the marks attached in increasing valuation order, allowing the two end pairs to attach at their terminal branching vertices. Any side of an edge containing two target marks has at least \(h\) leaves, because the target quartet lies between the two padding sets. Thus the obstruction persists under the pruning at any fixed \(\epsilon<1/4\) for large \(h\). This rules out extending the per-line positive-probability flag assertion directly to four places. Charts tailored to this single target can make a flag pass, so the example leaves open other ways to normalize a positive-density family.

The check enumerates all twelve middle patterns, tests the star calculation, checks the simultaneous three-place conclusion on 3,140 rational quartets after pruning, and verifies the four-place obstruction using exact integer valuations. [Exact check](check_valuation_anchors.py)
