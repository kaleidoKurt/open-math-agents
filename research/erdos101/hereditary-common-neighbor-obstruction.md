# A dense family can lose every carrier under external common-neighbor pruning

For a family \(\mathcal H\) of four-element subsets of a vertex set, its shadow joins two vertices when they belong to one retained member of \(\mathcal H\). Two different members of a linear family share at most one vertex. For \(x,y\in E\in\mathcal H\), the two members of \(E\setminus\{x,y\}\) are always common neighbors in the shadow. An *external* common neighbor lies outside \(E\).

There is a linear family with \(m^2\) carriers on \(7m-3\) vertices in which **every nonempty subfamily** has a carrier whose designated pair has zero external common neighbors in the shadow of that subfamily. The particular pair is consistently in the same two roles. Thus even the threshold of one external neighbor for one fixed role-pair cannot be obtained hereditarily by abstract removal or pruning. A real planar four-capped example with \(n^2\exp[-O(\sqrt{\log n})]\) actual four-lines has the same obstruction for every nonempty subfamily of its entire set of four-lines.

## Positive-density abstract example

For \(1\le i,j\le m\) take
\[
      E_{ij}=\{A_i,B_j,C_{i+j},D_{i+2j}\}
\]
on four disjoint roles. The \(C\) indices fill \(2,\ldots,2m\) and the \(D\) indices fill \(3,\ldots,3m\): for the latter, the intervals \([1+2j,m+2j]\) are consecutive or overlap for \(m\ge2\), with \(m=1\) immediate. Hence \(n=m+m+(2m-1)+(3m-2)=7m-3\). Every pair of the four linear forms \(i,j,i+j,i+2j\) has nonzero determinant, so two role values recover the unique carrier whenever it exists.

In a nonempty subfamily choose \(E_{ij}\) with least \(i-j\); any minimizer works. An additional common neighbor of \(A_i,B_j\) in role \(C\) would be \(C_{i+j+h}\) with \(h\ne0\), requiring both \(E_{i,j+h}\) and \(E_{i+h,j}\). Their values of the ordering functional are \(i-j-h,i-j+h\), one strictly below the minimum. A role-\(D\) common neighbor \(D_{i+2j+h}\) with \(h\ne0\) similarly requires \(E_{i,j+h/2}\) and \(E_{i+h,j}\). A nonintegral or out-of-range index already precludes the edge. Otherwise one of their ordering values \(i-j-h/2,i-j+h\) is strictly below the minimum. No common neighbor can be in role \(A\) or \(B\), since the shadow has no within-role edges. The entire common neighborhood is exactly \(\{C_{i+j},D_{i+2j}\}\), and the only \(K_4\) containing the pair uses the given carrier's four vertices.

This failure persists even for subfamilies drawn entirely from carriers with all six pairs rich in the **original** shadow. For \(m/3\le i,j\le2m/3\), fix any two of the four role values. Perturb the other two values independently by even nonzero integers \(h,k\) of magnitude at most \(m/100\). Any two resulting role values lift to integral parameters \(i',j'\), since the determinants have magnitude one or two and the perturbations are even. Each coordinate of the parameter perturbation has magnitude at most \(4m/100\), by the inverse two-by-two matrix, so \(1\le i',j'\le m\) for large \(m\). Thus each perturbation gives a four-clique in the full shadow, with both varying vertices outside the original carrier. There are \(\Omega(m^2)\) completions for **every** pair on each such interior carrier. A collinear-role triple from one carrier among the four chosen vertices imposes one nontrivial linear condition on \(h,k\) and can be discarded at cost \(O(m)\). Every nonempty selection of these \(\Omega(m^2)\) interior carriers still has the minimum obstruction in its own shadow.

An exact [finite verifier](check_hereditary_four_carriers.py) constructs the shadow separately for every nonempty subset and checks every tied minimizer by directly intersecting its endpoint neighborhoods.

| \(m\) | vertices | carriers | nonempty subfamilies checked | minimizing carriers checked |
|---:|---:|---:|---:|---:|
| 1 | 4 | 1 | 1 | 1 |
| 2 | 11 | 4 | 15 | 17 |
| 3 | 18 | 9 | 511 | 617 |
| 4 | 25 | 16 | 65,535 | 79,977 |

The abstract family has a straight-line display with marks \((0,i),(1,j),(1/2,s/2),(2/3,t/3)\) in the four roles. Its four level lines violate the four-point cap for large \(m\).

## A real four-capped near-quadratic example

Use only the first-factor sets \(X,Y\) from Section 2 of the [anchored two-sphere construction](anchored_spheres.md). They are subsets of distinct real spheres, outer and inner respectively. Put \(r=|X\cup Y|\). For \(M=2^k\) the construction gives at least \(f^3\) distinct ordered triples of outer vertices, with both strict trisections of each of their sides in \(Y\), where
\[
 f\ge M^{3k}/[2(2k)^9M^{15}],\qquad f\le |X|\le r\le 2(3M)^{3k}.
\]
Consequently \(\log r=3(\log 2)k^2+O(k)\) and \(f/r\ge\exp[-O(k)]\). There are at least \(f^3/r\ge r^2\exp[-O(\sqrt{\log r})]\) different ordered outer pairs \((a,b)\) with the two inner trisections: after fixing their first two vertices an ordered triple has at most \(r\) options for its third.

In a new affine coordinate put
\[
   S^*=(\{0\}\times X)\ \cup\
       (\{1/3\}\times Y)\ \cup\
       (\{2/3\}\times Y)\ \cup\
       (\{1\}\times X).
\]
This has \(n=2r\) points. A horizontal line meets at most two points since one level lies on one sphere. A nonhorizontal line meets each level at most once. Thus the full set is four-capped, and **every** four-line meets all four levels. Its outer points \((0,a),(1,b)\) determine it uniquely, and its inner point at height \(t\) has spatial coordinate \((1-t)a+t b\). Hence the previous ordered pairs give at least \(n^2\exp[-O(\sqrt{\log n})]\) four-lines.

Choose a linear functional \(u\) injective on \(X\), possible by avoiding the finite list of orthogonality hyperplanes. In any nonempty subfamily of the four-lines, choose outer endpoints \(a,b\) minimizing \(u(a)-u(b)\). Common neighbors must be at an interior height \(t\in\{1/3,2/3\}\), since no four-line contains two distinct points at one height. If such a neighbor lies on retained carriers with outer pairs \((a,b')\) and \((a',b)\), then
\[
       (1-t)a+t b'=(1-t)a'+t b,\qquad
       a'-a=\frac{t}{1-t}(b'-b).
\]
If \(b'=b\), these are the original endpoints and the original interior mark. Otherwise \(s=u(b')-u(b)\ne0\), and the two candidate ordering values differ from the chosen minimum by \(-s\) and \(t s/(1-t)\). Their signs are opposite. This excludes all external common neighbors and every other four-clique through the distinguished pair in the retained shadow.

A generic rational affine projection to the real plane is injective on the finite source and preserves noncollinearity of every noncollinear triple. It therefore gives a bijection of all pair-spanned lines with their complete marked traces; no additional four-lines appear. The original height labels and the minimizing proof transport through this identification, although the four projected role classes need not lie on level lines. This is a real obstruction for every fixed-power density threshold \(n^{2-\varepsilon}\). Its actual density tends to zero: each valid ordered pair satisfies \(2a+b\in3Y\), so their number is at most \(\sqrt{r E_+(X)}=o(r^2)\), by Cauchy–Schwarz for mixed additive energy and the four-cap energy estimate in Section 6 of the same construction note.

The original [common-neighbor criterion](CommonNeighborCriterion.lean) excludes only the two endpoints from its count and tests against all ambient four-lines. Its version with the retained shadow would count exactly two witnesses for the minimizing pair, even when the same pair has many ambient witnesses. The fixed-positive-density real implication remains open. The abstract example has positive density, and the real example obeys the four-point cap. The two examples locate the gap between six simultaneous ambient codegree bounds and a hereditarily self-supporting family.
