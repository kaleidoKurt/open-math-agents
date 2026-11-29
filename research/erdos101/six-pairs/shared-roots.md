# Four marks on one real line with linearly many simultaneous witnesses

A marked point \(x\) witnesses a carrier \(L\) if \(x\notin L\) and, for **each** of the four marks \(y\in L\), the line \(xy\) contains four marks. All lines and all their traces count in the ambient configuration.

**Real, line-dependent witnesses.** There is an absolute integer \(q_0\) and arbitrarily large rational planar sets \(T\), \(n=|T|\), with at most four points on every line, for which at least
\[
 \exp\!\left[\left(\tfrac83\log 2-o(1)\right)
                    \frac{\log n}{\log\log n}\right]
\]
distinct native four-point lines each have at least \(n/q_0\) witnesses. There is one ambient root set \(Q\) and one common set of base marks radial from every \(x\in Q\). The lower bound counts only witnesses in \(Q\), each working for all four marks of the given line. The qualifying subset of \(Q\) depends on the line. The **total** number of four-point lines of \(T\) is \(n^{1+o(1)}\) or smaller.

**Real, one pool for every line.** A different rational construction gives \((\log n)^2\exp[-O(\sqrt{\log\log n})]\) native four-lines and a single set of \(n-O(\log n)\) witnesses that work for every line and every base mark. The stronger line count in the first result and this global common pool have not been obtained together.

**Pseudolines.** One global pool of at least \(n/62\) marked roots works for at least \(n^2/62^2\) native four-mark carriers in a pseudoline configuration with no five on one pseudoline. This comparison uses nonstraight carriers. Neither real construction gives positive density for Erdős 101.

## Thirteen positions for roots, endpoints and interior witnesses

Work in a rational affine space with two tag coordinates followed by spatial coordinates. Write \(O=(0,0)\), \(e_i=(1,i)\) for \(i=0,1,2,3\). The endpoint tags are \(e_i\), and spoke \(i\) has two intermediate tags \(k e_i/(k+1)\), with
\[
 (K_0,K_1,K_2,K_3)=(\{1,2\},\{1,2\},\{1,3\},\{2,3\}).
\]
This 13-point tag set has precisely five lines with four or more tags. These are the line of the four \(e_i\) and the four lines \(Oe_i\), each holding exactly four tags. Here is a small transparent check. A line through \(O\) meets each ray only at \(O\) unless it is that ray. A line off \(O\), written \(aX+bY=1\), hits exactly one possible point on each ray. Hitting all four requires the four values \(a+bi\) to belong, respectively, to
\[
 \{1,3/2,2\},\quad\{1,3/2,2\},\quad
 \{1,4/3,2\},\quad\{1,4/3,3/2\}.
\]
The first two imply that the step is an integer multiple of \(1/2\). A nonzero step would span at least \(3/2\) across an interval of length one. The common values of all four sets consist only of 1. The full exact enumeration gives 30 two-point lines, six three-point lines, and the five four-point lines.

For an ordered pair of shifts \(p,p'\), put
\[
 v_i=(3-i)p+i p'\qquad(0\le i\le3).
\]
The four points \((e_i,v_i)\) lie on a line with equally spaced marks. Its intersections with endpoint tags \(e_0,e_3\) recover \(p,p'\), including order. For a root \((O,x)\), the segment to \((e_i,v_i)\) has the indicated intermediate tag at parameter \(k/(k+1)\), where its spatial coordinate is \((x+k v_i)/(k+1)\). One root is a witness for all four base marks precisely when all eight required points are present, for these designated intermediate tags.

## One bin captures eight translations at positive density

For each sufficiently large \(d\) divisible by three, the existing sign-lattice lemma gives an index-\(s\) lattice \(\Lambda\subset\mathbb Z^d\), \(2^{d/3}<s<2^{d/3+1}\), and \(P\subset\Lambda\cap(\{1\}\times\{-1,1\}^{d-1})\) with
\[
 \min_{0\ne z\in\Lambda}\|z\|^2\ge d/100,\quad
 h=|P|\ge 2^{2d/3-3},\qquad
 h^{-1}\sum_{p\in P}(x\cdot p)^2\le2\|x\|^2 .
\]
For completeness, choose the kernel of a uniform linear form modulo the prime \(s\). The number of nonzero integer vectors shorter than \(\sqrt{d/100}\) is below \(1.09^d\), using the Gaussian weight \(\exp(-4\|z\|^2)\), so these are excluded with probability \(1-o(1)\). Distinct allowed signs are pairwise independent modulo \(s\) as membership events. Their number has mean \(\mu=2^{d-1}/s\) and variance at most \(\mu\). Each off-diagonal sign moment has mean zero and variance at most \(\mu\). Chebyshev and a union bound give \(h\ge\mu/2\) and absolute off-diagonal moments at most \(\mu/(2d)\) simultaneously. Row sums bound the normalized second-moment matrix by 2. [Sign-lattice lemma and original two-endpoint version](../popular-translations-sign-lattice.md)

Write \(B(r)=\{x\in\mathbb Z^d:\|x\|\le r\}\), \(b(r)=|B(r)|\). Choose \(d\le R\le2d\) such that \(b(R+80)\le Kb(R)\) with \(K=4^{160}\). Rounding each coordinate of \(z/4\) maps \(B(3d)\) into \(B(d)\) with at most \(4^d\) preimages per point. The product of the first \(\lfloor d/80\rfloor\) ratios for successive intervals of length 80 starting at \(d\) is at most \(4^d\), giving the claim for large \(d\).

At each \(x\in B(R)\), at least half of \(p\in P\) satisfy \(|x\cdot p|\le4d\), by the moment bound. At least \(h^2/4\) ordered pairs satisfy that condition for both entries. For every such pair, \(\|v_i\|\le3\sqrt d\), \(|x\cdot v_i|\le12d\), and for all eight translations
\[
 \left|\|x+k v_i\|^2-\|x\|^2\right|
 \le 2(3)(12d)+3^2(9d)=153d .
\]
Thus the eight outputs belong to \(B(R+80)\) and to the same \(\Lambda\)-coset as \(x\). With \(w=d/200\), use shells \(S_j=\{z:jw\le\|z\|^2<(j+1)w\}\). All eight output indices differ from the input index by at most \(D=30601\). A coset in one shell is cap-two. On either side of the foot of the perpendicular from zero to a line, squared norms of two collinear points on that side differ by at least the squared distance between them. That distance is at least \(d/100>w\) for distinct coset points.

A bin consists of a coset \(u\), an input index \(0\le j\le800d\), and eight output indices \(j_{ik}\) in \([j-D,j+D]\). Empty negative-index shells cause no problem. Put \(Q=u\cap S_j\cap B(R)\), \(W_{ik}=u\cap S_{j_{ik}}\cap B(R+80)\). Let \(N\) be the maximum size of these nine sets, and \(E\) the number of triples \(x,p,p'\) passing all eight tests in that bin. Set \(L=2D+1\), \(U=L^8(1+8K)\). Summing over all bins gives
\[
 \sum E\ge h^2 b(R)/4,\qquad
 \sum N\le L^8\{b(R)+8b(R+80)\}\le U b(R).
\]
For the second inequality, each possible output point in a specified slot occurs for at most \(L\) input indices and \(L^7\) choices of the remaining output indices. The number of bins is at most \(B_*=s(800d+1)L^8\). Bins with \(N<b(R)/(8B_*)\) account for at most \(h^2 b(R)/8\) triples since \(E\le h^2 N\). A remaining bin therefore satisfies
\[
 N\ge b(R)/(8B_*),\qquad E\ge\gamma h^2N,\qquad \gamma=1/(8U).
\]
At least \(\gamma h^2/2\) ordered pairs have at least \(\gamma N/2\) common inputs in this bin, since each can have at most \(N\). Call them \(F\). The cube of coordinate radius \(\lfloor\sqrt d\rfloor\) is in \(B(d)\); the bin count is \(\exp(O(d))\). The upper estimate \(b(3d)\le e^{9d}(1+\sqrt{\pi d})^d\) follows by weighting points with \(\exp(-\|z\|^2/d)\). Together they give \(\log N=(d/2)\log d+O(d)\).

## All actual lines, including unintended ones

In the root tag use \(Q\). At intermediate tag \((i,k)\) use vectors \(W_{ik}/(k+1)\). At \(e_i\) use \(v_i\) for every pair in \(F\), deleting duplicate points within the tag. Every root counted for a pair lies off its native line and has the four required full spokes. Distinct base marks are visible on distinct rays from *each* root. Distinct endpoint tags are on distinct tag rays, and in one endpoint tag the line joining two distinct marks stays in that tag.

Each root or witness fiber is cap-two by the shell argument. Each base fiber is cap-four because all its coordinates take values in \(\{-3,-1,1,3\}\); at least one coordinate varies injectively on a nonconstant spatial line. A line with nonconstant tag projects injectively onto a tag line, which has at most four tags. This establishes the cap throughout the full configuration. Every four-line meets a base mark, since each four-tag line does and only base fibers can contain four collinear points. There are at most \(4h^2\) base marks. Thus \(L_4(T)\le4h^2 n=n^{1+o(1)}\).

The size obeys \(N\le n\le9N+4h^2\le10N\) for large \(d\). Take \(q_0=\lceil20/\gamma\rceil\). All \(|F|\ge \gamma h^2/2\) carriers are distinct even when \(p=p'\), by their two extreme tags. The relation \(\log n=(d/2)\log d+O(d)\) and the lower bound on \(h\) give the advertised coefficient \(8\log 2/3\). A generic rational affine projection into \(\mathbb Q^2\) preserves all distinct pairs and the noncollinearity of all noncollinear triples. Indeed each bad condition is a proper algebraic zero set, and the finite union can be avoided over \(\mathbb Q\). This preserves exactly the marked trace of every spanned line.

The eight-output construction cannot provide a fixed positive fraction of witnesses **common to all** of an unbounded set of its counted lines. For a global pool \(A\subset Q\) and the outer endpoint choices \(B=\{3p:(p,p')\text{ retained}\}\), one has \(A+B\subset W_{0,1}\). If \(a+b=a'+b'=z\) with distinct representations, then \(z,z+(a-a'),z-(a-a')\) are three distinct collinear points in \(A+B\). Since \(W_{0,1}\) is cap-two, \(|A||B|\le N\). At the last endpoint use \(B'=\{6p'\}\) in \(W_{3,2}\) to get the same bound. Consequently a single pool of \(\rho n\) witnesses through these prescribed spokes supports at most \(\rho^{-2}\) ordered pairs. This obstruction is specific to the marked root fiber and prescribed spoke architecture. Here a base-to-root join can only meet the two stated intermediate tag fibers, so it in fact accounts for all witnesses in \(Q\) to those joins.

## One global pool by ternary sums

Take any rational cap-four set \(H\) of \(h\) distinct points in a projective space \(\mathbb P(V)\), viewed as directions, with rational nonzero vector representatives \(v_1,\ldots,v_h\). Embed it as the hyperplane at infinity in \(\mathbb P(\mathbb Q\oplus V)\). In its affine part put
\[
 X=\left\{\sum_{i=1}^h a_i c_i v_i:a_i\in\{0,1,2\}\right\}.
\]
Choose generic nonzero rational \(c_i\). For any two distinct words their point difference is a nonzero vector polynomial, since at least one single coefficient is nonzero. For any noncollinear triple of words, the two difference vectors \(a,b\) of their digit words have some nonzero minor \(a_i b_j-a_j b_i\). In the wedge of the two spatial differences, the coefficient of the distinct monomial \(c_i c_j\) is \((a_i b_j-a_j b_i)v_i\wedge v_j\ne0\). Avoiding all finitely many zeros preserves the cap-three of the ternary cube, whose varying coordinate takes only three values. Hence \(|X|=3^h\). A line inside the hyperplane at infinity meets at most four marks; every other line meets at most three finite marks and at most one point at infinity. Through every \(x\in X\) the line in direction \([v_i]\) contains precisely the three words obtained by varying digit \(i\), together with that marked point at infinity. Distinct directions give distinct lines through \(x\).

A rational linear map on homogeneous representatives to \(\mathbb Q^3\) can preserve the vector ranks of all independent subsets of sizes 1, 2 and 3, again by excluding finitely many proper algebraic conditions. The induced projective projection preserves the exact line traces, including those wholly at infinity upstairs. Choose a final rational affine chart containing every projected mark. We obtain \(n=3^h+h\) rational planar points, and *every* member of \(X\) simultaneously witnesses *every* native line from \(H\).

For \(H\) take an unbounded rational family with \(h^2\exp[-O(\sqrt{\log h})]\) native four-lines. One explicit source is the integer sphere-and-trisection construction with rational projection in the [local proof](../hereditary-common-neighbor-obstruction.md). The near-quadratic construction originates with [Solymosi and Stojaković](https://arxiv.org/abs/1107.0327). The claimed bound follows from \(h\sim\log n/\log 3\). Each four-line of the enlarged set meets one of the \(h\) direction marks, so the entire four-line count is at most \(hn=O(n\log n)\).

There is a limit to compressing this construction by special choices of the generator lengths. If the full ternary sumset of \(h\) nonzero vectors is cap-four, all its binary subsums are distinct, hence it has at least \(2^h\) points. Otherwise there is a nontrivial relation with coefficients in \(\{-1,0,1\}\). Isolate any nonzero term \(w\), so the remaining generators express the same \(w\) as a signed sum, with disjoint support. Translate the ternary digit box by its all-ones center so each digit now ranges over \(\{-1,0,1\}\). Vary the isolated generator and the signed sum independently through \(-w,0,w\); this gives \(-2w,-w,0,w,2w\) in the centered sumset, contradicting the cap. Therefore native direction lines in any such model number at most \(\binom{\log_2 n}{2}\), up to integer rounding. This is a restriction on full ternary sums, not an upper bound on general real configurations with one global pool.

## One global pool at positive density for pseudolines

In the same 13-tag diagram use one integer spatial coordinate. Take every \(x,p,p'\in\{0,\ldots,m-1\}\), \(m\ge2\). At base tag \(i\) put all attained \(v_i\). At each intermediate tag use the **whole** integer interval \(0,\dots,(1+3k)(m-1)\), scaled by \(1/(k+1)\). All eight completions work for every ordered pair and every root. Outer base tags have \(m\) points each, and the two middle ones have \(3m-2\) each. For the latter, the intervals \(2p+[0,m-1]\) attain all integers from 0 to \(3(m-1)\). There are three \(k=1\) slots, three \(k=2\) slots, and two \(k=3\) slots. Including the \(m\) roots gives exactly \(n=62m-49\) marks, \(m^2\) designated native lines and \(m\) global witnesses.

Generic rational projection of this three-dimensional precursor to the plane preserves all of its traces. Every spanned line with five or more marks is a tag fiber, by the tag proof. Pass to the projective dual line arrangement. All crossings of multiplicity greater than four are duals of those fibers, and none is a required four-way crossing. Around each high crossing choose a disk meeting only the participating strands, avoiding all other crossings and disks. In the disk replace their concurrent crossing by the adjacent swaps of any reduced word reversing the strand order. Boundary order agrees, every pair crosses exactly once, and all new crossings are double. This gives \(n\) projective pseudolines with no five meeting and the prescribed four-way crossings intact. Goodman’s projective point–pseudoline duality, applied to the strands and all their crossing points, gives a pseudoconfiguration with one pseudoline through every pair of marks. Its four-mark carriers correspond exactly to the surviving four-way crossings, including every prescribed native carrier and spoke. [Goodman, projective duality for pseudoline arrangements](https://www.sciencedirect.com/science/article/pii/0012365X80900965)

## Exact finite check

Run `python3 -B shared-roots-check.py` from this directory. It enumerates the pair-spanned lines by primitive integer line equations. For finite affine source examples it clears denominators and projects via \((\sum z_i b^i,\sum z_i b^{di})\) in source dimension \(d\), with \(b=2D^2+3\) and coordinate diameter \(D\). Every minor is a distinct base coefficient and has magnitude at most \(2D^2\). A highest nonzero coefficient dominates all lower ones, so the projection is faithful.

* A rational 220-mark model has 8 designated native lines, 4 roots witnessing all 8, and 96 distinct required spokes. All 104 four-point lines, 192 three-point lines and 22,890 two-point lines were enumerated. This is a small direct geometric check; the bin argument supplies asymptotic linear density.
* At \(m=3\) the pseudoline precursor has 137 marks, 9 native lines, 3 global roots, and 60 distinct required spokes. Every overfull line is a tag fiber. The verifier checks each native line and each required spoke against its full actual trace.
* With four direction marks on one native line, the ternary construction gives 85 rational marks, 81 global roots and 109 actual four-lines. Each root has four distinct required spokes, all with exact four-point trace.

[Exact checker](shared-roots-check.py)
