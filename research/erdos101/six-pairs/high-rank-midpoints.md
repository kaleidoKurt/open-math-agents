# High cycle rank can coexist with shared labels on every four-point line

There are rational cap-four planar sets with \(n^{2-o(1)}\) four-point lines such that **every** one of those lines contains a midpoint triple. Yet for every fixed \(\theta>0\), the full multiplicative cycle-gain rank on **any** \(\theta\)-fraction of the actual four-point lines tends to infinity. The two properties hold in the same realization. This tests whether proving the bounded-rank premise is necessary to find group labels. Here the labels are simply \(a(p)=p,\ b(q)=q,\ c(r)=2r\) in the additive group of the plane, injective in each role.

Let \(k\) tend to infinity and use the first \(k\) odd primes \(p_i\). Above a pair of affinely independent tags \(A_i,B_i\) put two auxiliary tags at parameters \(2\) and \(t_i=2/(2-p_i)\), with \(A_i,B_i\) at \(0,1\). Use disjoint pairs of coordinate unit vectors for the \(A_i,B_i\) in \(\mathbb R^{2k}\). A line joining two different types meets no other mark besides its endpoints. This follows by projecting onto the \(k\) coordinate sums within each pair, where the types are distinct vertices of a simplex and a line varying between types is injective on its image.

Choose \(M\to\infty\) with \(\log p_k=o(\log M)\), and \(D\to\infty\), for example \(D=k+2\) and \(M=\lceil\exp(k^2(1+\log p_k))\rceil\). Among the words in \(\{0,\ldots,M-1\}^D\), choose a common squared norm \(R\) containing the most words. Write \(U\) for that sphere layer, with \(|U|\ge M^D/(DM^2+1)\). Among the ordered pairs of distinct words choose a common inner product \(J\) supporting the most pairs. Write \(E\) for their number. Then \(E\ge |U|(|U|-1)/(DM^2+1)\) and \(J<R\).

At each of \(A_i,B_i\) use every mark with word in \(U\). At parameter \(t=2,t_i\) use exactly the words \((1-t)u+tv\) from ordered pairs with \(u\cdot v=J\). All points within one tag fiber have the same norm in word space, since

\[
       \|(1-t)u+tv\|^2=((1-t)^2+t^2)R+2t(1-t)J .
\]

Thus a line within a fiber has at most two points. Within one type every other line projects injectively to the parameter line, so there are at most four marks. Any four-point line uses all four tags and is determined by its words \(u,v\) at zero and one. Its mark at two has word \(2v-u\), whose squared norm is \(5R-4u\cdot v\). Membership of this fiber forces \(u\cdot v=J\). Conversely every such pair supplies all four marks, so there are **exactly \(E\) actual four-point lines of each type**. A generic rational affine projection to \(\mathbb R^2\) preserves all distinctness and all noncollinear triples, and therefore reflects all four-lines. It preserves affine parameters on each line.

Every carrier has a midpoint at parameter one between the marks at zero and two. On the oriented pair with parameters zero and one, the gains for exteriors two and \(t_i\) have ratio \(2(t_i-1)/t_i=p_i\). This is a length-two closed walk using the parallel alternatives on that same line. Hence a subfamily containing one line of type \(i\) already has \(p_i\) in its full cycle-gain group. At least \(\lceil\theta k\rceil\) types are required for \(\theta kE\) carriers, and distinct primes are multiplicatively independent. In contrast, selecting only the two endpoints of the midpoint pair and its midpoint as exterior gives gain \(-1\) everywhere.

Each auxiliary digit has \(O(p_k M)\) possibilities after clearing the denominator fixed at its tag. Thus \(n\le4k(O(p_k M))^D\). The lower estimate for \(E\) gives \(kE=n^{2-o(1)}\), while \(n\ge2k|U|\) and \(E\le|U|^2\) give \(kE/n^2\le1/(4k)\). This leaves fixed positive density open. At the known near-quadratic scale, a search restricted to the full rank of all exterior choices can miss an exact additive solution on every line. [Bound for bounded full rank](bounded-rank-fourth.md) · [Solymosi and Stojaković's sphere construction](https://arxiv.org/abs/1107.0327)

The exact planar check uses the primes \(3,5,7,11\) and six binary words of weight two. It verifies every line through every pair of the projected integer points, as well as each midpoint and each asserted cross-ratio. [Reproduce the finite example](check_high_rank_midpoints.py)
