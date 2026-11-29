# Cubic capture for dense partial group multiplication tables

## The theorem

Fix \(\delta>0\). Let \(S\) consist of \(n\) real projective points, at most four per line. Let \(X,Y,Z\) be finite subsets of a group \(G\). Label three disjoint subsets of \(S\) bijectively as \(A_x,B_y,C_z\), respectively. Suppose \(E\subseteq X\times Y\) contains at least \(\delta n^2\) pairs. For each \((x,y)\in E\) assume \(xy\in Z\) and \(A_x,B_y,C_{xy}\) are collinear.

For all sufficiently large \(n\) in terms of \(\delta\), one absolutely irreducible real cubic contains **all three marks on at least \(c(\delta)n^2\) of the original pairs**, where \(c(\delta)>0\). The group may vary with \(n\). The lines may each contain an arbitrary fourth point.

The advance over our earlier integer-grid test is that three injective labels in any group suffice, with just one multiplication relation per selected line. No geometric parameterization of those labels is assumed. The proof combines published structure and density theorems with a finite cubic seed and a count that forces many seeds onto the same curve. The geometric and additive-combinatorial parts below are a written proof. The finite counting and the conditional implication for the exact registered target have separate Lean proofs. [Previous grid test](grid-closure.md) · [Lean file](TableCapture.lean)

## 1. A finite seed on one cubic

Suppose a complete \(10\)-by-\(10\) table supplies collinear triples \(A_i,B_j,C_{i+j}\), with \(0\le i,j\le9\), and all 39 named points distinct. Two different triples share at most one mark, so their carrier lines are distinct under the four-point limit. Six lines from the cells
\[
 ((0,1),(1,2),(2,0)),\qquad ((0,2),(1,0),(2,1))
\]
meet across these two groups in precisely the nine distinct marks \(A_0,A_1,A_2,B_0,B_1,B_2,C_1,C_2,C_3\). Translate both indices by \(a,b\) to obtain the same nine-point configuration \(Q(a,b)\). If a cubic contains eight of its marks, the ninth follows from the nine-point theorem. [Green and Tao, Proposition 4.1](https://arxiv.org/pdf/1208.4714#page=25)

The two products of the three line equations are independent real cubics through \(Q(0,0)\). Some nonzero linear combination also vanishes at \(B_3\). The configuration \(Q(0,1)\) then supplies \(C_4\), and \(Q(1,0)\) supplies \(A_3\). Having \(A_i,B_i\) up to \(j\) and \(C_1,\ldots,C_{j+1}\), use \(Q(j-2,1),Q(j-1,0),Q(0,j-1)\), in that order, to gain \(C_{j+2},A_{j+1},B_{j+1}\) for \(3\le j\le8\). For \(11\le t\le17\), take \(a+b=t-3\) with \(0\le a,b\le7\). Then \(Q(a,b)\) gives \(C_t\). The two extreme symbols, \(C_0\) and \(C_{18}\), are unnecessary. The finite verification checks each application of the nine-point theorem by listing its intersections. [Exact check](check_table_capture.py)

This cubic is absolutely irreducible. Three complex lines account for at most twelve of the marks, since a complex line through two real points is real. In a decomposition into a line and an irreducible conic over \(\mathbb C\), consider the five disjoint triples \((A_j,B_j,C_{2j})\), \(1\le j\le5\). The line factor can meet at most four of their fifteen points. One entire triple would therefore lie on the irreducible conic, which meets its carrier line at most twice. In particular the ten row marks determine the cubic uniquely among irreducible cubics by Bézout. This extends the earlier overlapping-grid argument for integer-indexed spokes.

## 2. Keeping the original edges during group extraction

Throughout, constants may depend on \(\delta\). Apply the dense bipartite graph theorem of Fox and Sudakov to \(E\). The number of vertices on both sides is between \(2\sqrt{\delta}\,n\) and \(2n\). We obtain subsets \(U,V\) whose induced graph retains \(\gg_\delta n^2\) original edges and has \(\gg_\delta n^2\) length-three paths between each cross-pair. For fixed \(u\in U,v\in V\), the path \((u,v_1,u_1,v)\) gives
\[
 uv=(uv_1)(u_1v_1)^{-1}(u_1v).
\]
All three factors before inversion belong to \(Z\). The first and third recover \(v_1,u_1\) for the fixed endpoints. Choose one endpoint pair per product in \(UV\). Representations for different products are disjoint among at most \(|Z|^3\) ordered triples. Hence \(|UV|=O_\delta(n)\). [Fox and Sudakov, Theorem 3.1](https://arxiv.org/pdf/0706.1920#page=6)

Tao's small-product covering theorem supplies a finite \(K\)-approximate group \(H\), with \(|H|=O_\delta(n)\) and \(K=O_\delta(1)\), covering \(U\) by \(O_\delta(1)\) sets \(xH\) and \(V\) by \(O_\delta(1)\) sets \(Hy\). Keep one product of such translates that contains \(\ge\gamma n^2\) original edges for a fixed \(\gamma>0\). In particular \(|H|\gg_\delta n\). Write \(|H^5|\le Dn\), with \(D=D(\delta)\). The distinction between left translates for rows and right translates for columns matters in this step. [Tao, Theorem 4.6](https://arxiv.org/pdf/math/0601431#page=11)

## 3. Long powers or an elementary abelian subgroup

Fix an integer \(M=M(\delta)\) large enough that a subset of \([2M]^2\) of density \(\gamma/(8D^2)\) contains a translate of a common positive integer dilate of \(\{0,\ldots,9\}^2\). This is finite multidimensional Szemerédi. [Furstenberg and Katznelson](https://www.cs.umd.edu/~gasarch/TOPICS/vdw/ergodicsz.pdf)

The structure theorem for approximate groups gives a coset nilprogression \(P\subset H^4\) with \(|P|\gg_\delta n\), bounded rank and step, and bounded normal-form constant. Write \(F\) for its finite kernel. A sufficiently long side provides a lift \(g\) of its generator of order \(>100M\), with \(g^i\in H^4\) for \(|i|\le2M\). Indeed the powers in this range belong to \(P\) and local properness gives distinct quotient powers through \(100M\) when the side exceeds the corresponding constant times \(100M\). If all sides stay below that fixed threshold, the volume bound gives \(|P|\le O_{\delta,M}(1)|F|\). Thus \(F\subset H^4\) grows arbitrarily large with \(n\) in this case. [Breuillard, Green and Tao, Definitions 2.6–2.8 and Theorem 2.10](https://arxiv.org/pdf/1110.5008#page=12)

A sufficiently large finite group has an abelian subgroup of arbitrarily large prescribed order. If a large abelian subgroup of \(F\) has an element of order \(>100M\), its powers again work. Otherwise its exponent divides \({\rm lcm}(1,\ldots,100M)\). The classification of finite abelian groups forces an elementary abelian subgroup \(W=(\mathbb F_p)^{3k}\) for some \(p\le100M\) and any required fixed \(k\), once \(n\) is large. Rank bounds for every such prime together with the exponent bound would bound the order. This cyclic/elementary-abelian dichotomy for large multiplication tables also appears in work of Long and of Nenadov, Sudakov and Tyomkyn. We require control of the original marked edges after localizing an arbitrary ambient group. [Long, Theorem 2.5](https://arxiv.org/pdf/1902.07693#page=3) · [Nenadov, Sudakov and Tyomkyn](https://arxiv.org/pdf/1902.07614#page=3)

### Excluding the elementary abelian case

Partition the rows and columns into cosets \(uW,Wv\). Every coset touching the retained row or column set lies in \(xH^5\) or \(H^5y\), respectively. Thus there are at most \(Dn/|W|\) occupied cosets per side. Some ordered coset pair carries edge density at least \(\gamma/D^2\) in \(W^2\). Take \(k\) sufficiently large for density Hales–Jewett with alphabet \((\mathbb F_p^3)^2\) at that density, uniformly over the finitely many eligible \(p\). A combinatorial line permits **every** row and column letter on the same nonempty set of active blocks. The fixed coordinates can be absorbed into the two translates. We obtain a complete group table for \(K=\mathbb F_p^3\) with labels \(u'\iota(i),\iota(j)v',u'\iota(i+j)v'\) for an injection \(\iota:K\hookrightarrow W\). [Density Hales–Jewett theorem](https://arxiv.org/abs/0910.3926)

These three disjoint classes form a dual 3-net in the complex plane. Every two points in different classes determine a completed triple, by the group law. Any further point from the three classes on that carrier would yield another completed triple there. Two different triples have at least five distinct marks in their union. The characteristic-zero classification of group-realizing dual 3-nets excludes the elementary abelian group of rank three (its order is at least eight). This eliminates this case. [Korchmáros, Nagy and Pace, Theorem 1.1](https://arxiv.org/pdf/1104.4439#page=2)

## 4. Gluing enough grids to capture original triples

In the remaining case partition each row coset of \(\langle g\rangle\), in the order \(u g^i\), into consecutive intervals of length between \(M\) and \(2M\). Use the order \(g^j v\) on column cosets. In a finite cycle, split into intervals of these lengths using one fixed origin. In an infinite coset, use intervals of length \(M\). Every entire row interval touching \(xH\) lies in \(xH^5\), because every displacement uses a power of absolute exponent at most \(2M\). Entire occupied column intervals lie in \(H^5y\). Each side therefore has at most \(Dn/M\) occupied intervals.

Call an ordered pair of intervals dense if it contains at least \(\gamma M^2/(2D^2)\) retained edges. The other interval pairs account for at most \(\gamma n^2/2\). Each dense pair contains at most \(4M^2\) edges, so there are at least \(\beta n^2\) dense pairs for \(\beta=\gamma/(8M^2)\). Pad each such rectangular array into \([2M]^2\) and extract one dilated \(10\)-by-\(10\) grid at the density used to choose \(M\). Its labels are
\[
       a g^{is},\qquad g^{js}b,\qquad a g^{(i+j)s} b .
\]
The stride \(1\le s\le2M\) and the order bound make all nineteen sums distinct. Section 1 gives an irreducible cubic for every chosen grid.

There are at most \(2Mn\) row keys \((a,s)\). All grids with one key have the same ten row marks, hence the same cubic. Discard keys used fewer than \(q n\) times, with \(q=\beta/(4M)\). At least \(\beta n^2/2\) grids remain. The row key determines the row interval. For that key every grid comes from a different column interval, so the common cubic contains at least \(qn\) different column marks. Bézout bounds the number of cubics this rich by
\[
        \binom{n}{10}\Big/\binom{\lfloor qn\rfloor}{10}=O_\delta(1)
\]
for sufficiently large \(n\). Each ten-element subset belongs to at most one such cubic. Pigeonholing gives a single cubic containing the indicated marks in \(\gg_\delta n^2\) grids. Choose edge \((i,j)=(0,1)\) from each of them. They are distinct original edges since they belonged to different interval pairs. This proves the theorem.

## 5. The exact missing implication

In the registered problem let \(T\subset S\) have at least \(\tau n\) marks, each on at least \(\tau n\) four-point lines. Counting incidences gives at least \(\tau^2 n^2/4\) distinct such lines. Choose one mark of \(T\) as the row on each and choose two other marks as column and symbol. A random three-coloring of the physical points retains the chosen three in their respective roles with probability \(1/27\) per line, so disjoint roles cost only a constant factor.

It is sufficient to show that some choice of roles with rows in \(T\) admits a subfamily of at least \(\alpha(\tau)n^2\) triples with group labels as above. By the theorem, one cubic then contains at least \(c(\alpha)n^2\) original pairs. Each row occurs with at most \(n\) columns, giving at least \(c(\alpha)n\) distinct zeros **inside \(T\)**. A homogeneous cubic vanishing at these affine real marks dehomogenizes to a nonzero polynomial of degree at most three. This proves the conclusion of the exact registered step under the stated extraction hypothesis. Lean checks the pair count and the implication to the actual upstream definition. [Registered target](https://lefttosolve.com/p/Erdos101.erdos_101.R1.H1) · [Lean file](TableCapture.lean)

There is a purely algebraic test for the label requirement. Form the group with one generator per physical mark in each role and relations \(r_i b_j=c_k\) for the chosen triples. The table embeds in some group exactly when the canonical generators are distinct within each role, by the universal property. Even if the fibers of the canonical maps have bounded size \(K\), independently retaining one representative per fiber in each role preserves at least \(K^{-3}\) of the triples in expectation. This criterion describes a mathematical condition. The word problem for arbitrary finitely presented groups does not give a general decision procedure.

## 6. Two limits on trying to force labels

**A real prescribed table can fail.** Two \(2\)-by-\(2\) rectangles with distinct row and column marks have symbols \((u,v;w,z)\) and \((u,v;w,z')\). In every group the three prescribed corners force \(z=w u^{-1}v=z'\). The linked certificate constructs **21 integer points with exactly eight four-point lines and 162 ordinary lines** realizing these rectangles with \(z=(90,117)\) and \(z'=(20,23)\). It enumerates all 210 pairs. This failure concerns simultaneous labeling of these eight prescribed triples. Selecting the triples or a dense subfamily is still possible in principle. [Exact coordinates and incidence check](check_table_capture.py) · [Lean proof of the group identity](TableCapture.lean)

**Density and pair uniqueness alone cannot force the required subfamily, even if roles can be chosen.** For arbitrarily large \(n\), take each four-subset of an \(n\)-set independently with probability \(a/n^2\), with \(a>0\) a small absolute constant. There are \((a/24+o(1))n^2\) expected blocks and \(O(a^2n^2)\) expected pairs of blocks meeting in at least two vertices. A \(4\)-by-\(4\) array using four rows, four columns, at most seven symbols and sixteen distinct blocks uses at most \(4+4+7+16=31\) vertices. Its expected count is \(O(n^{31}(a/n^2)^{16})=o(1)\), as there are only finitely many intersection patterns. Remove a block from each violating pair and array. Taking expectations shows there is a linear four-uniform system with \(\Omega(n^2)\) blocks and no such array. Its degree sum and the degree bound \((n-1)/3\) give a linear set of marks of linear degree.

Every positive-density group-labeled subfamily would supply such an array by Sections 2–3 without any use of plane geometry. The long-power case supplies four consecutive grid indices with seven sums. In the elementary abelian case take four successive multiples for \(p\ge5\), a subgroup of order four for \(p=2\), or \(\{0,e,2e,f\}\) with independent \(e,f\) for \(p=3\), whose sumset has seven elements. The sixteen group triples share at most one point pairwise, so belong to sixteen distinct blocks of size four. This is an abstract obstruction. Realizability of the block system in the plane is not asserted.

A different sufficient condition dispenses with the cubic entirely and makes the needed role of the fourth real point testable. [Homogeneous-lift bypass](projective-lift-bypass.md)
