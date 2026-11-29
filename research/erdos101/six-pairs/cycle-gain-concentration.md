# How often a specified product can occur around real lines

Choose an affine coordinate \(x\) separating a cap-four planar set \(S\) of \(n\) marks. For distinct \(p,q,d\) on a line put \(g_d(p,q)=(x_p-x_d)/(x_q-x_d)\). Fix \(k\ge3\) and any nonzero real number \(\lambda\). The number of ordered simple \(k\)-cycles of marks, together with a choice of a third mark \(d\) on each edge, whose product of directed gains is \(\lambda\), is

\[
              O_k\!\left(n^k e^{-c(\log(2n))^{1/7}}\right).
\]

This is uniform in \(\lambda\), including values depending on the configuration. The exterior marks may differ on every edge. Requiring all the carriers to contain four marks only decreases the count.

Fix in order the \(k-2\) vertices other than the endpoints \(p,q\) of one edge, writing the cycle \(p,q,v_2,\ldots,v_{k-1},p\). Fix also the exterior choices on edges within the fixed chain. They have product \(T\), taken as one if the chain has no edges. Define candidate weights

\[
       w_p=g_{d'}(v_{k-1},p),\qquad
       w_q=\lambda/(T g_{d''}(q,v_2)).
\]

There are at most two choices at each physical mark in each endpoint role. On the requested cycles \(w_p g_d(p,q)=w_q\). Thus the two endpoints have representatives whose difference points towards \(d\). The pair-direction bound gives \(O(n^2e^{-c(\log(2n))^{1/7}})\) endpoint choices for each fixed chain. A physical carrier accounts for at most a constant number of ordered endpoint and exterior choices. Summing over the chains gives the claim. [Pair-direction theorem](two-lift-directions.md) · [Lean checks of the pair and cycle identities](TwoLiftPairs.lean)

For \(k=3\) and a noncollinear triangle, gain one is exactly the condition that the three exterior side marks are collinear. In the projective frame of the triangle vertices, their representative rows are proportional to \((1,-g_1,0),(0,1,-g_2),(-g_3,0,1)\). Their determinant is \(1-g_1g_2g_3\). Hence the estimate bounds the number of complete quadrilaterals whose three sides carry the chosen third marks. It gives the same bound when those sides each also carry a fourth mark.

## Both behaviors near the quadratic exponent

There are rational cap-four sets with \(n^{2-o(1)}\) four-point lines and zero such mixed gain-one triangles on four-point sides for every exterior assignment. The same sets have \(n^{3-o(1)}\) mixed triangles at a suitable fixed exterior assignment. [Nine-tag construction and exact example](menelaus-nine-tags.md)

There are also rational cap-four sets with \(n^{3-o(1)}\) gain-one noncollinear triangles on four-point sides. To see this, change the parameters of that construction. Orient the base sides \(AB,BC,CA\), parametrizing each from zero to one. On the first two sides add marks at \(2,-1\). On the third add marks at \(-1/3,-1\). Use the same uniform word fibers on base tags. At an added tag with parameter \(t\), use all \((1-t)u+tv\) from eligible pairs of words. Each fiber has one fixed squared norm by the common pair histogram and thus at most two points on a line. A line moving between tags meets each tag at most once. No template line has more than four tags since all are on the three edges of a triangle, none at the intersection of the other two edges except the shared base vertices.

For every uniform word triple use the exterior marks at \(2,2,-1/3\) on the three cyclic sides. The gains are \(2,2,1/4\), so their product is one. The base tags make the triangle noncollinear. A generic rational projection preserves all collinearities and the affine ratios. The alphabet sizes of auxiliary digits grow by at most a fixed multiple, with denominators dividing three. The multinomial counts of the nine-tag construction give \(n^{3-o(1)}\) distinct triangles and \(n^{2-o(1)}\) distinct carriers. Thus a fixed power saving for this triangle count would fail.

## A consequence for projections from two lines through a shared mark

Take distinct four-point lines \(L,M\) meeting at a marked \(d\). Match any two of the other marks of \(L\) to two of the other marks of \(M\). Their connecting lines meet in a projective point \(o\). They are distinct, and \(o\) lies on neither \(L\) nor \(M\). Uniformly in \(o\), only \(O(n^2e^{-c(\log(2n))^{1/7}})\) ordered carrier pairs can arise this way.

Indeed for every mark \(p\ne o\) take its at most three other marked partners \(p'\ne o\) on \(op\). Using fixed representatives, there is a linear functional on \(\operatorname{span}(\hat o,\hat p)\) with values one at \(\hat o\) and zero at \(\hat p'\). Its value \(f\) at \(\hat p\) is nonzero. Use the finite lift \(\hat p/f\). On the successful pair \(L,M\), the functional vanishing on \(M\) and normalized to one at \(\hat o\) supplies two such lifts on \(L\). Their difference is along \(d\). The two-point bound controls the distinct \(L\). For each \(L\) and fixed \(o\), the choice of \(d\), of one other mark \(p\) and of its partner \(p'\) leaves at most constantly many \(M\), since \(d,p'\) determine \(M\). Consequently, if at least \(\delta n^2\) four-lines existed, the \(\Omega_\delta(n^3)\) ordered pairs meeting at a mark would generate \(\gg_\delta n e^{c(\log(2n))^{1/7}}\) distinct centers. The earlier three-point matching criterion needed a hypothesis on the cross-ratios to guarantee enough matched pairs. [Projection construction with three matches](marked-perspectives.md)
