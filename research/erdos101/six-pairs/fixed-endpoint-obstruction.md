# Fixed endpoints can hide an additive table on every line

For every fixed \(\theta>0\) there are connected rational cap-four configurations with \(n^{2-o(1)}\) actual four-point lines, all of one projective shape, with the following properties.

* Every carrier admits the **same three pointwise-injective additive label maps** after choosing its three roles.
* With two natural endpoints specified, on **any** \(\theta\)-fraction of all the carriers, allowing **either** remaining mark as exterior on each line, the group of products on simple four-cycles of the endpoint graph has unbounded rank. The independent generators already occur on the vertices of one bipartite grid.

The density of the examples tends to zero. They test which choice of roles a proof at fixed positive density must allow.

## Shared word fibers and fixed projective shape

Take \(k\) left and \(k\) right base tags, the coordinate unit vectors of \(\mathbb R^{2k}\). To each ordered left-right type \(ij\) assign a different odd prime \(P_{ij}\). On the tag line from zero at the left vertex to one at the right vertex add two parameters

\[
             t_{ij}=\frac{P_{ij}}{P_{ij}-1},\qquad
             s_{ij}=\frac{2P_{ij}}{2P_{ij}-1}.
\]

On the oriented base pair the two exterior gains are \(P_{ij}\) and \(2P_{ij}\). Thus their ordered cross-ratio is two on every physical carrier.

In word space take a maximal common squared-norm layer \(U\subset\{0,\ldots,M-1\}^D\), with squared norm \(R\). Put \(m=|U|\ge M^D/(DM^2+1)\). In a bipartite graph with two copies of \(U\), use all ordered pairs of distinct words with a common dot product \(J\) chosen to maximize their number \(E_0\). Then \(J<R\) and \(E_0\ge m(m-1)/(DM^2+1)\). Keep a connected component with maximum edge count \(E\), with respective word sets \(U_L,U_R\). We have \(E\ge(E_0/m)^2\): a bipartite component with \(v\) vertices and \(e\) edges has \(\sqrt e\le v/2\), so \(e\le\sqrt E\,v/2\), and there are at most \(2m\) vertices in total.

Place all words of \(U_L\) at every left tag and all of \(U_R\) at every right tag. At each auxiliary tag of parameter \(h=t_{ij},s_{ij}\), include exactly the words \((1-h)u+hv\) from the \(E\) retained edges. Each tag fiber lies on a sphere because the squared norm is \(((1-h)^2+h^2)R+2h(1-h)J\). Thus a line within one fiber contains at most two marks.

Any line through four other marks must project to four distinct collinear tags. All tag vectors have at most two nonzero coordinates. On an affine line any active coordinate is nonzero at at least three of four distinct parameters. Four tags have at most eight nonzero coordinate entries in all, so at most two coordinates are active on their line. Those coordinates must be one of the assigned left-right pairs, with exactly its four tags. On any such carrier the words \(u,v\) above its two base tags determine the other two. The norm condition at \(t_{ij}\ne0,1\) forces \(u\cdot v=J\), so \(u,v\) are one of the \(E\) edges. Conversely all these pairs give actual carriers. Thus the complete count is \(k^2E\). The incidence graph of the four-point carriers and marks is connected: its base-pair graph replaces each vertex of a connected bipartite word graph by \(k\) copies with all possible edges between neighboring groups. Every auxiliary mark lies on a carrier. A generic rational affine projection to the plane preserves all noncollinear triples and all affine ratios on carriers.

Choose \(D=k+2\) and \(M\to\infty\) so fast that \(\log(\max P_{ij})=o(\log M)\). Every word digit in an auxiliary fiber has \(O((\max P_{ij})M)\) possible numerators over its fixed denominator. Consequently \(n\le (2k+2k^2)(O((\max P_{ij})M))^D\), while the lower bound for \(E\) gives \(k^2E=n^{2-o(1)}\). For the upper density estimate put \(b=\min(|U_L|,|U_R|)>0\). Each auxiliary word has at most \(b\) preimage pairs, since specifying one input and the output determines the other. Therefore \(n\ge 2kb+2k^2E/b\) and \(k^2E/n^2\le1/(16k)\).

## The labels and the independent four-cycles

For type \(ij\) solve \(\alpha+\beta=1,\ \alpha t_{ij}+\beta s_{ij}=1\). Both coefficients are nonzero. Give each mark at \(t_{ij}\) label \(\alpha\hat p\) in the first role, each mark at \(s_{ij}\) label \(\beta\hat q\) in the second role, and each right base mark label \(\hat r\) in the third role, using the projected homogeneous representatives with last coordinate one. Each auxiliary physical mark belongs to a single tag type, so its coefficient is well-defined across all its carriers. Distinct marks determine distinct homogeneous directions, giving injectivity within each role. The two weighted vectors sum to the third one by affine interpolation. This gives the claimed labels on **all** original lines.

Now retain any \(\theta k^2E\) carriers and require their left and right base marks to be the endpoints. The \(E\) ordered word edges partition the carriers into edge sets of actual \(K_{k,k}\)'s: for fixed \((u,v)\), all left marks use \(u\) and all right marks use \(v\). Some copy retains at least \(\theta k^2\) edges.

In its retained graph, repeatedly select a four-cycle and remove one of its edges until the graph is four-cycle-free. A four-cycle-free bipartite graph with \(k\) vertices per part has \(O(k^{3/2})\) edges, by counting pairs of neighbors and using Cauchy–Schwarz. There were therefore at least \(\theta k^2-O(k^{3/2})\) selected cycles. In the odd-prime exponent vectors of their gain products each pivot edge has coordinate \(+1\) or \(-1\) and that coordinate is zero on all later cycles. Different edges in this copy have different odd primes. Thus their vectors are linearly independent. Changing any exterior between \(s_{ij}\) and \(t_{ij}\) alters only the exponent of two. This proves the lower bound for **every** permitted exterior assignment.

## A shorter sufficient test for the positive result

The bounded-rank proof can be run on any selection of one ordered pair and exterior per original line. It needs a bound on the number \(K\) of ordered cross-ratio shapes in the underlying family and a rank bound \(r\) only for the group generated by **simple four-cycle products on these selected edges**. The cross-ratios themselves may lie outside that group. Indeed the tree argument uses the cross-ratio list to bound the middle gaps, and the final packing argument measures only the four-cycle products. For algebraic elements of the selected group in a field of degree \(D_0\), the same counting proof with \(R_0=1+r\) gives the necessary inequality

\[
    (\log(2n))^{1/7}\ll R_0^2\log(2R_0/\delta)
                         + R_0\log(2K)+R_0\log(2D_0).
\]

The degree term again drops for totally real algebraic gains. The new factor follows by taking the one shared ordered cross-ratio from a list of \(K\), then using the same simultaneous middle-level count. If no external shape bound is known, it suffices to bound the rank of the group generated by the two-edge cross-ratio comparisons and the simple four-cycle products. The unit equation then bounds \(K\). The construction above shows how a prescribed endpoint choice can defeat this test on a connected family already admitting additive labels. [Quantitative proof](bounded-rank-fourth.md) · [Two-point direction theorem](two-lift-directions.md) · [Exact connected example](check_fixed_endpoints.py)
