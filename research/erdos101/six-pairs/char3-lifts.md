# A bounded finite field cannot explain a quadratic number of real four-point lines

For each fixed prime power \(q\), an injective assignment of \(n\) real marks to points of \(\mathrm{PG}(k-1,q)\), in any dimension \(k\), makes only \(o_q(n^2)\) of their real four-point lines collinear in both geometries. The bound is uniform over the rank, label assignment, and choice of distinct real carriers. In particular, an arbitrary restriction or relabeling of the characteristic-three example misses the fixed-density threshold for Erdős 101. An explicit abstract four-point system meets the six common-neighbor tests and escapes every such bounded-field description. The real unrestricted bound remains open in this argument.

## The twelve-label obstruction in characteristic three

Let \(V=\mathbb F_3^d\). Take four disjoint sets of labels \(A_x,B_y,C_z,D_w\) and designate the blocks

\[
             e(x,y)=\{A_x,B_y,C_{x+y},D_{x-y}\}.
\]

The full example has \(4\cdot3^d\) marks and \(9^d\) blocks. Any pair in different roles specifies exactly one block, since every two of \(i,j,i+j,i-j\) are independent linear forms over \(\mathbb F_3\). This is the four-part design obtained by deleting a codimension-two projective subspace from the ternary projective geometry. [Earlier construction and its exact common-neighbor counts](../quartic_common_neighbors.md)

For \(v\ne0\), consider the nine blocks at

\[
             (x+iv,\;y+jv),\qquad i,j\in\mathbb F_3.                    \tag{1}
\]

These use twelve distinct labels, three per role. Any two blocks share exactly one label. Indeed the four kernels of the displayed forms are all four directions in \(\mathbb F_3^2\). Each label lies on three blocks and no label lies on every block. In an injective cap-four real placement the nine supporting lines are distinct, as any two blocks together have seven labels. Every two of these lines meet at their shared marked point and a third line passes through it. They do not all pass through a single point. For instance one line has four distinct marked intersections, each shared with two others. Dually this gives nine noncollinear real projective points with no ordinary joining line. Choosing an affine chart missing the nine points contradicts real Sylvester–Gallai. The twelve forced incidences may coexist with any additional incidences outside the template. [Dijkstra's proof of Sylvester–Gallai](https://www.cs.utexas.edu/~EWD/transcriptions/EWD10xx/EWD1016.html)

Identify \(V^2\) with the words of length \(d\) over the nine-letter alphabet \(\mathbb F_3^2\). A combinatorial line varies a nonempty coordinate set by one common letter \((i,j)\) and fixes everything else. Its nine words have exactly form (1), with \(v\) the indicator of the variable set and its fixed coordinates supplied by \(x,y\). Hence the retained pairs contain no combinatorial line. The density Hales–Jewett theorem gives \(o(9^d)\) retained blocks. Here and below \(D(s,\beta)\) is any threshold beyond which a subset of density at least \(\beta\) in the \(s\)-letter word cube contains a combinatorial line. [Polymath, Theorem 1.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v175-n3-p06-p.pdf)

## Arbitrary restrictions, including unbounded ambient rank

Let the total number of *occupied* labels across the four roles be \(n\). The following compression argument works over every fixed \(\mathbb F_q\) for the four forms

\[
             x,\quad y,\quad x+y,\quad x+\lambda y,
             \qquad \lambda\in\mathbb F_q\setminus\{0,1\}.
\]

It also applies to any abstract target block family that forbids the full \(q\)-by-\(q\) template in these roles. Set \(m=\lceil\log_q(2n)\rceil\) and \(Q=q^m\), so \(2n\le Q<2qn\). Choose a uniformly random linear map \(f:V\longrightarrow\mathbb F_q^m\), without a surjectivity condition. Keep a label if its image within its own role is unique among the occupied labels. Two distinct indices within one role collide with probability \(1/Q\). For any designated block, the union bound over its four labels has at most \(n-4\) competitors in total. Thus the probability it survives is at least \(1-(n-4)/Q\ge1/2\).

If at least \(\delta n^2\) designated blocks are retained, some \(f\) preserves at least \(\delta n^2/2\) of them with unique labels. Their compressed first and second indices are distinct as ordered pairs, so they give density at least \(\delta/(8q^2)\) in \((\mathbb F_q^m)^2\). The same \(f\) in all roles preserves the forms. For \(m\ge D(q^2,\delta/(8q^2))\), Hales–Jewett supplies a whole \(q\)-by-\(q\) grid with the same nonzero indicator direction in both arguments. Each compressed label in the grid has a unique original label, so all incidences lift consistently, even though \(f\) can have a large kernel and need not be injective on all the input.

For \(q=3\), (1) gives the contradiction. More precisely, if \(h_{m,9}\) is the largest number of words of length \(m\) over nine letters containing no combinatorial line, then the original count is at most \(2h_{m,9}\) for \(m=\lceil\log_3(2n)\rceil\). Division by \(n^2\) and \(h_{m,9}=o(9^m)\) prove uniform \(o(n^2)\). This uses no ambient-density hypothesis.

## Projective labels over any fixed finite field

Suppose a family of distinct real four-point carriers on \(n\) marks has an injective projective labeling in \(\mathrm{PG}(k-1,q)\) with at least \(\delta n^2\) compatible carriers. Compatibility means that their four labels are collinear over \(\mathbb F_q\). The case \(q=2\) has no such four-point line. For \(q\ge3\), choose a random linear map \(\pi:\mathbb F_q^k\to\mathbb F_q^2\). On the vector two-space representing any compatible carrier its restriction is invertible with probability

\[
       p_q=(1-q^{-2})(1-q^{-1}).
\]

This is \(16/27\) at \(q=3\). Some choice therefore preserves at least \(p_q\delta n^2\) carriers; if it preserves one, it is surjective. Each of their four rays projects to a different direction. Fix the most frequent unordered set of four directions, retaining at least \(p_q\delta n^2/T_q\) carriers for \(T_q=\binom{q+1}{4}\).

Choose coordinates on the quotient so that the four directions have representatives \((1,0),(0,1),(1,1),(1,\lambda)\), where \(\lambda\ne0,1\). This follows by using the first two directions as basis and scaling the basis so the third has both coordinates one. Put \(V=\ker\pi\) and fix a linear section of the quotient. A label over each chosen direction now has a unique representative equal to the section of the indicated vector plus a kernel index. On a surviving two-space, the first two representatives form its basis. Therefore the kernel indices of its third and fourth representatives are \(x+y\) and \(x+\lambda y\), respectively. This obtains exactly the setup of the compression proof with at most \(n\) occupied labels. One may use \(m=\lceil\log_q(2n)\rceil\) for the original \(n\) even when some roles lose points.

Hales–Jewett now gives four classes of \(q\) real marks and \(q^2\) distinct real carriers, one for each \((i,j)\in\mathbb F_q^2\). Every pair of marks in two different classes occurs on exactly one of these carriers, since every pair of the four forms is independent. In the real projective dual, the four classes become four classes of lines, and the \(q^2\) carriers become distinct points. Every two lines from different classes meet at one such point, with exactly one line from each class. This is an embedded real 4-net of order \(q\). Korchmáros, Nagy and Pace proved that an embedded 4-net over a field of characteristic zero requires a square root of \(-3\) in that field. This excludes \(\mathbb R\). One sufficient threshold is

\[
     \lceil\log_q(2n)\rceil\ \ge\
        D\!\left(q^2,\frac{p_q\delta}{8q^2T_q}\right).
\]

In characteristic three the elementary Sylvester–Gallai proof suffices. All bounds concern real lines with distinct supports. The cap guarantees this whenever the inputs are distinct native four-label blocks. For the 4-net argument itself, distinct real carriers would suffice even if extra real marks lay on some of them. An extra *grid* mark on a carrier would repeat a cross-class pair assigned to another carrier. [Korchmáros–Nagy–Pace, Theorem 4.2](https://arxiv.org/pdf/1306.5779#page=7)

The uniform \(o_q(n^2)\) holds for a fixed bound \(b\) on the number of physical marks mapping to any one projective label. At most \((b-1)n/2\) carriers have a repeated image inside their quadruple, by counting colliding pairs. For the rest, independently choose a uniform representative from each nonempty fiber. Each compatible quadruple survives with probability at least \(b^{-4}\). Positive quadratic density would therefore produce an injectively labeled subconfiguration with at least \(b^{-4}(\delta n^2-O_b(n))\) carriers on at most \(n\) marks. Its size tends to infinity by pair uniqueness. This contradicts the injective result. A bounded collection of bounded-field encodings still accounts for \(o(n^2)\) carriers in total.

**The full characteristic-three quartic.** For \(s=3^k\), consider all \((t,t^4)\) over \(\mathbb F_s\). The square nonzero parameters give the projective points \([1:x^2:x^8]=[x:x^3:x^9]\). The last display is linear over \(\mathbb F_3\) before projectivization. A line pulls back to the kernel of a nonzero linearized polynomial of degree at most nine, so for \(k\ge3\) a pair of distinct rays spans exactly four marked rays on its carrier. Multiplication of \(t\) by any nonsquare \(u\) takes this picture to the nonsquare class by the plane map \((t,y)\mapsto(ut,u^4y)\). Each class contains \(h=(s-1)/2\) points and \(h(h-1)/12=(s-1)(s-3)/48\) four-lines. These two families are disjoint by the degree-four cap. Their sum equals the exact total \((s-1)(s-3)/24\) for the full graph. Consequently every native four-line is internal to one of the two classes. The projective result excludes positive-density real retention of *any restriction* of the full graph, even as \(k\) grows. For \(k=1,2\) the claim follows directly from the same total count and the elementary square parametrization. [Full quartic count and ternary projective representation](../fixed_cross_ratio_sections.md)

## A separate localization inside the original ternary space

The following argument finds actual cosets before any compression. Suppose \(0<\delta\le1\) and at least \(\delta n^2\) ternary blocks are designated among four sets \(A,B,C,D\) of total size \(n\). View the blocks as a bipartite graph on \(A,B\). Let \(X\subset A\) be the indices of degree at least \(\delta n/2\). Edges from \(X\) number at least \(\delta n^2/2\), so \(|X|\ge\delta n/2\). Each edge sum is in \(C\). If \(E(X,B)\) counts all equal sums \(x+b=x'+b'\), Cauchy–Schwarz gives

\[
       E(X,B)\ge \delta^2 n^3/4,\qquad
       E(X,B)^2\le E(X)E(B),\qquad E(B)\le n^3.
\]

The middle inequality follows by expressing the mixed energy as the inner product of the two difference multiplicities. Hence \(E(X)\ge |X|^3/K\) with \(K=16\delta^{-4}\). Apply Reiher–Schoen with \(\varepsilon=1/4\). It gives \(Y\subset X\) of size at least \(3|X|/(4\sqrt K)\ge\delta^3 n/16\) and \(|Y-Y|\le L|Y|\), where \(L=2^{51}K^4\). The difference-set form of Green–Ruzsa's bounded-exponent theorem places \(Y\) in \(a+H\), where \(H\le V\) has \(|H|\le L\,3^{\lfloor 2L^2\rfloor}|Y|\le M_\delta n\), with \(M_\delta=L\,3^{\lfloor 2L^2\rfloor}\). [Reiher–Schoen, Theorem 1.2](https://arxiv.org/pdf/2308.10245#page=2) · [Green–Ruzsa, Theorem 6.1(b)](https://arxiv.org/pdf/math/0403338#page=8)

Write \(\rho=\delta^4/32\). Since \(Y\) was chosen *inside* the high-degree set, its incident edges number at least \(\rho n^2\). For a coset \(J\) of \(H\), their number with \(y\in B\cap J\) is at most \(|B\cap J|\,|C\cap(a+J)|\), because \(y\) and \(x+y\) recover \(x\). Those \(J\) with \(|C\cap(a+J)|<\rho n/2\) contribute at most \(\rho n^2/2\) altogether. At most \(2/\rho\) other cosets occur. One \(b+H\) therefore contributes at least \(\rho^2 n^2/4=\delta^8 n^2/4096\) edges. Their four roles lie in

\[
         a+H,\quad b+H,\quad a+b+H,\quad a-b+H.
\]

After translating these cosets to \(H\), the blocks have density at least \(\delta^8/(4096 M_\delta^2)\) in \(H^2\), and \(|H|\ge |Y|\ge\delta^3 n/16\). Hence the dimension of \(H\) grows with \(n\) at fixed \(\delta\), and the ternary grid follows directly in the source. The degree pruning and the last coset pigeonhole are needed when the retained edge set is prescribed.

## Why the six pair tests cannot force a bounded-field encoding by counting alone

Use the integer table

\[
      e(i,j)=\{A_i,B_j,C_{i+j},D_{i-j}\},\qquad 1\le i,j\le m .
\]

It is a linear four-uniform system with \(n=6m-2\) labels and \(m^2\) distinct blocks. On every block with \(m/3\le i,j\le2m/3\), every one of its six pairs has at least \(\lfloor m/8\rfloor\) common neighbors off the block. For a pair of roles \(s,t\), choose a third role \(r\). Increase the original \(r\)-label by any positive even \(h\le m/4\). Solve for a new lattice block holding \(s\) fixed and changing \(r\) by \(h\), then solve separately holding \(t\) fixed with that same new \(r\)-label. Each inverse two-by-two matrix has determinant denominator one or two and coefficients of absolute value at most one. Thus the altered coordinates stay integral and in \([1,m]\) for \(m\ge12\). Each \(h\) produces a different common neighbor outside the original block. This gives \(\Omega(n^2)\) six-pair carriers at a fixed linear threshold. [Earlier integer construction and its stronger frame counts](../hereditary-common-neighbor-obstruction.md)

The table has an injective representation of its **blocks** as real lattice points \((i,j)\), and of its **labels** as distinct real level lines \(i=c,\ j=c,\ i+j=c,\ i-j=c\). The nine-block ternary template cannot occur under *any* relabeling. Every pair of its nine distinct sites would belong to a real level line through a third chosen site. They cannot all be collinear since all twelve of the distinct level lines would then coincide. Sylvester–Gallai rules this out. For arbitrary fixed \(q\), a full compressed \(q\)-by-\(q\) four-role template would embed a 4-net on these real level lines and sites, which the same Korchmáros–Nagy–Pace theorem forbids. Equivalently, dualize the level lines to real marks. The table's designated carriers are distinct, so the projective labeling theorem applies. Thus even an arbitrary reassignment of the labels to any projective geometry over a bounded finite field explains only \(o(n^2)\) of these \(m^2\) blocks. The same holds for a bounded number of encodings with bounded label collisions.

In the real dual picture the four long parallel classes become long collinear subsets, violating the cap. The local straight-line representation proves failure of the *combinatorial inverse*. The existing five-by-five obstruction also shows that the whole integer table cannot be re-realized with a real four-cap. Neither argument excludes a different real cap-four system with many six-pair carriers. [Finite obstruction for the integer table](references/four-direction-table.md)

The fixed field size is essential to this argument. Choosing larger and larger primes can transfer any particular rational point configuration and its exact finite incidence data, by avoiding the finitely many prime divisors of denominators and nonzero minors. The threshold above depends on \(q\); it gives no uniform exclusion of these transfers.

## Finite certificate

The dependency-free [exact check](char3_check.py) verifies the nine-block template, all \(729\) quotient maps \(\mathbb F_3^3\to\mathbb F_3^2\), the complete quartic over \(\mathbb F_{27}\), and all six pairs on each interior block for \(m=24\). The outputs are 36 certified pair intersections on twelve triple labels, 432 preserving maps per projective line, 26 quartic four-lines split \(13+13\), and at least 24 external common neighbors across the six tests on all 81 interior blocks of the 142-label integer table.
