# Sharp worst-case agreement with abelian group labels

Let \(H\) be a family of at least \(\delta n^2\) four-element blocks on \(n\) points, any two blocks sharing at most one point. A line counts if three of its distinct points have injective labels in their respective disjoint roles and the first two labels sum to the third. We count the original four-element blocks, once each.

* One can always label at least \(c_\delta n\log n/\log\log n\) original blocks using a cyclic group of order \(4n\). Any designation of a first-role mark on each block is allowed.
* There is an absolute \(\delta_0>0\) and, for all sufficiently large \(n\), a linear system of at least \(\delta_0n^2\) blocks for which **every abelian group** and every choice of the three roles give at most \(C n\log n/\log\log n\) labeled blocks. On these examples the universal nonabelian lower bound \(c n^{4/3}(\log n)^{1/3}\) is asymptotically larger. [Nonabelian construction](incidence-group-extraction.md)
* The bad examples can also be chosen to share at most \(C'n\) full four-point lines with any labeled real planar point configuration with no five collinear. Thus a separate argument is essential to draw a conclusion about the Erdős problem from an abstract obstruction.

Constants in the second and third assertions are absolute. All statements concern sufficiently large \(n\). Here is a proof.

## Cyclic labels from a pair of random permutations

Color and order the four roles as in the linked construction. This leaves at least \(\beta n^2\) original blocks, \(\beta\ge4^{-4}\delta\). For each third-role mark \(s\), the cells \((i,j)\) of its blocks form a matching \(M_s\) between the first and second pools. Different \(M_s\) have disjoint sets of cells. Each has size at most \(n\). There are at least \(\beta n/2\) symbols of degree at least \(\beta n/2\), since the smaller symbols account for at most \(\beta n^2/2\) blocks. Trim the large matchings to a common size \(d=\lfloor\beta n/2\rfloor\), and write \(m\) for their number.

Pad each side with dummy points up to \(N=4n\). Give each side independent uniform bijective labels \(X_i,Y_j\) in \(\mathbb Z/N\mathbb Z\). For any fixed \(b\), the cells with \(X_i+Y_j=b\) form a uniform perfect matching on the whole board. Let \(H_{s,b}\) count its intersection with \(M_s\). Set \(t=\lfloor(\log n)/(2\log\log n)\rfloor\) and \(\mu=\binom dt/(N)_t\), where \((N)_t=N(N-1)\cdots(N-t+1)\).

Connect symbol \(s\) to label \(b\) when \(H_{s,b}\ge t\). The probability of this edge lies in \([3\mu/4,\mu]\). Indeed the expected number of prescribed \(t\)-subsets hit is \(\mu\). Conditional on hitting any one prescribed subset, the remaining matching is uniform on \(N-t\) rows and columns. The chance of any extra hit is at most \((d-t)/(N-t)\le1/4\). Events of hitting *exactly* each prescribed subset are disjoint, proving the lower bound.

Two distinct edges in the same row or the same column of this symbol-label graph have joint probability at most \(2\mu^2\) for large \(n\). For a fixed label and two symbols, prescribe \(t\) cells of each symbol. Their cells are disjoint. If a row or column repeats the event is impossible, and otherwise the chance is \(1/(N)_{2t}\). For a fixed symbol and two labels, the two prescribed subsets of \(M_s\) must be disjoint. Condition on all \(X_i\). The \(2t\) prescribed column labels either conflict or their chance is \(1/(N)_{2t}\). Sum over choices of both subsets. In both cases the extra factor is at most \((N)_t^2/(N)_{2t}\le2\), since \(t^2/N\to0\).

Let \(e\) be the number of edges and \(D_2\) the sum of the squares of *all* degrees in this graph. Then
\[
 \mathbb E e\ge 3mN\mu/4,\qquad
 \mathbb E D_2\le 2mN\mu+2mN(m+N)\mu^2.
\]
The \(2\nu\) endpoints of a maximal matching of size \(\nu\) cover every edge. Hence \(e\le\sqrt{2\nu D_2}\). A second use of Cauchy–Schwarz, now on the probability space, gives \(\mathbb E\nu\ge(\mathbb E e)^2/(2\mathbb E D_2)\). Also
\[
 \mu\ge \left(\frac{d-t+1}{Nt}\right)^t\ge (c_\beta/t)^t,\qquad n\mu\longrightarrow\infty .
\]
Since \(m\asymp_\beta n\), some choice has a matching of size \(\Omega_\beta(n)\). Give each matched symbol its matched cyclic label. These labels are distinct and each preserves at least \(t\) original blocks. The selected row and column labels are already injective. This proves the lower bound.

## All abelian groups at once

Use three formal copies of the \(n\) physical points. In \(\mathbb Z^{3n}\) there are at most \(n^3\) basic relation vectors \(e_{A,i}+e_{B,j}-e_{C,k}\), each of Euclidean norm \(\sqrt3\). Denote this set by \(R\). A labeling in any abelian group induces a homomorphism from \(\mathbb Z^{3n}\), with kernel \(K\). Partial within-role injections can be extended to full ones by adjoining free abelian summands for unused points.

We bound the number of possible patterns \(R\cap K\), including groups with arbitrary torsion. Choose a maximal rationally independent subset of \(R\cap K\), of size \(q\le3n\), and let \(L_0\) be its integral span. Its index in its saturation \(V=(\mathbb QL_0)\cap\mathbb Z^{3n}\) is at most \(3^{q/2}\). Indeed some \(q\) coordinate projections give a nonzero determinant of these basis vectors. Projection is injective on the rational span, and the index of the projected \(L_0\) in \(\mathbb Z^q\) is this absolute determinant. Hadamard bounds it by \(3^{q/2}\). The rank-zero case is immediate.

Whenever an accepted vector lies outside the current lattice, adjoin it. Each such step decreases the positive integral index in \(V\) by a factor of at least two. Thus fewer than \(6n\) vectors suffice to generate all of \(R\cap K\) as a lattice span \(L\), in the sense that \(R\cap L=R\cap K\). Indeed \(L\subseteq K\) and every accepted vector lies in \(L\). The number of possible patterns is at most \((n^3+1)^{6n}\), by listing generators with padding. For a pattern from within-role injections, at most \(n^2\) ordered triples are accepted since the first two points determine the unique output label. At most \(n^3\) four-sets contain one of those triples. This permits free choice of role order and omitted point on each block.

Independently choose each four-set with probability \(p=a/n^2\), with a sufficiently small positive absolute \(a\). The number \(X\) of chosen four-sets has mean \((a/24+o(1))n^2\) and is at least half its mean with probability tending to one. The expected number of distinct pairs of chosen blocks sharing at least two vertices is \(O(a^2 n^2)\). Choose \(a\) small enough that with probability at least \(3/4\) this count is at most one quarter of \(\mathbb E X\), by Markov's inequality. Removing a block for each offending pair leaves a linear system of positive quadratic size.

For a fixed injective abelian pattern, the mean number of chosen candidate four-sets is at most \(an\). The chance at least \(h\) are chosen is at most \((ean/h)^h\) by counting \(h\)-subsets. At \(h=\lceil Cn\log n/\log\log n\rceil\), its logarithm is at most \(-(C-o(1))n\log n\). Take \(C>20\). A union bound over all patterns gives failure probability tending to zero. The property persists on deleting blocks. Also every point has degree at most \((n-1)/3\) in the resulting linear system. The total degree is \(\Omega(n^2)\), so a linear number of points have linear degree, as in the marked-set hypotheses.

## Testing the same examples against real realizability

A real affine configuration has \(2n\) coordinate variables. The collinear triples are the zero pattern of the \(\binom n3\) orientation determinants of degree two. The zero-pattern theorem of Rónyai, Babai and Ganapathy gives \(\exp(O(n\log n))\) possibilities. Each pattern with distinct points and no five collinear has at most \(\binom n2/6\) four-point lines, since each uses six different pairs. The expected overlap of a *fixed* such pattern with our random blocks is therefore \(O(1)\). The chance of \(h\) or more common blocks is at most \((C_0/h)^h\). Taking \(h=\lceil C'n\rceil\) with \(C'\) large makes the union bound over every planar pattern tend to zero. This can be imposed in the same sample as the abelian upper bound. Conversely, a greedy disjoint matching has \(\Omega_\delta(n)\) blocks in any such dense linear system, as each chosen block meets at most \(4n\) others. Disjoint prescribed blocks can be realized as four-point real lines by choosing their carriers and marks in generic position. Thus the minimal order of the maximum full-block overlap with a real configuration is linear. [Rónyai, Babai and Ganapathy, Theorem 1.1](https://people.cs.uchicago.edu/~laci/papers/zero.pdf)

The linear overlap estimate also holds simultaneously against all projective configurations representable over any commutative field, even in arbitrary ambient dimension. Pass to an infinite extension if needed and generically project to a plane, preserving independence of every list of at most three representatives. This preserves distinct marks and all collinear triples. Nelson's rank-three count across all fields is \(\exp(O(n\log n))\), so the same overlap estimate applies. [Nelson, end of Section 3](https://arxiv.org/pdf/1605.04288#page=3)

One can also impose a simultaneous upper bound for every matrix dimension \(k\) and every field. Use \(m=3nk^2\) scalar variables for three lists of \(n\) matrices and \(N=k^2n^3\) degree-two integer polynomials, of coefficient height one, to test \(A_iB_j=C_s\) entrywise. Nelson's zero-pattern theorem across all characteristics bounds the number of patterns by \(\exp(8k^2n\log n)\) for all \(1\le k\le n\) and large \(n\). Indeed \(\binom{2N+m}{m}\le\exp((6+o(1))k^2n\log n)\), and at the claimed bound the additional logarithmic factor in his theorem is polynomial in \(n\), uniformly in this range. Extend partial injections after passing to an infinite field extension when needed. [Nelson, Theorem 2.1](https://arxiv.org/pdf/1605.04288#page=2)

Put \(Y=k^2\log n\) and \(h_k=\lceil A nY/\log(2+Y)\rceil\), with \(A>20\). The logarithm of \(h_k/(ean)\) is at least \((1-o(1))\log Y\) uniformly since \(Y\ge\log n\). Thus the binomial tail per pattern is at most \(\exp(-(A-o(1))k^2n\log n)\). Sum over all patterns and \(1\le k\le n\). For \(k>n\) the threshold exceeds the size of the resulting linear block system. On the same abstract example as above the agreement of any \(\mathrm{GL}_k\) labeling is therefore
\[
                O\!\left(\frac{n k^2\log n}{\log(2+k^2\log n)}\right)
\]
simultaneously in dimension and field. For \(h=c n^{4/3}(\log n)^{1/3}\) the binomial exponent \(h\log(h/(ean))\) has order \(n^{4/3}(\log n)^{4/3}\). Equivalently, inverting the displayed bound, agreement on \(h\) blocks requires \(k=\Omega_c(n^{1/6}(\log n)^{1/6})\). Fixed quadratic density requires \(k=\Omega_c(\sqrt n)\). The abelian estimate is uniform in rank and requires no matrix representation.

[Finite checks of the matching and probability computations](check_incidence_labels.py)
