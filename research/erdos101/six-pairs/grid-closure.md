# Testing cubic closure on an arbitrary set

Let \(S\) be a finite set of \(n\) real planar points with no five on a line. Start with at most nine marks. Whenever three distinct lines meet another three distinct lines in nine distinct marked points and eight are already selected, select the ninth. The lines may include any secants of \(S\).

All points reached this way lie on a single real cubic, possibly reducible. The ten homogeneous cubic coefficients satisfy at most nine initial linear constraints, so choose any nonzero solution. The two products of the three line equations are cubics with nine distinct intersections and no common component. The nine-point form of Cayley–Bacharach puts the remaining point on the chosen cubic at each iteration. This argument works for every sequence of rule applications. [Green and Tao, Proposition 4.1](https://arxiv.org/pdf/1208.4714#page=25)

Consequently, by the earlier written estimate for secants containing two prescribed-curve marks, only \(O(n^{2-\eta_3})\) four-point lines of \(S\) have even two marks in such a closure, for a fixed \(\eta_3>0\). If a family contains at least \(\delta n^2\) four-point lines, covering a fixed positive fraction of them this way requires \(\Omega_\delta(n^{\eta_3})\) different closures. This consequence depends on the written estimate. [Two-mark secant estimate](https://github.com/kaleidoKurt/open-math-agents/blob/9c3ea764552e2f6b399b13fb9a7b480ccdab5d9f/research/erdos101/bounded-degree-secants.md)

Choosing one triple per four-point line produces a linear triple system, meaning two different triples share at most one vertex. Density and linearity alone cannot force even one complete three-by-three grid. Gishboliner and Shapira constructed quadratic-size linear triple systems with no such grid. It remains possible that the fourth marks, other collinear triples, or real geometry force enough closures to reach a contradiction. [Gishboliner and Shapira, Theorem 1](https://arxiv.org/abs/2010.14469)

## A real-label obstruction for the finite-field example

The grid-free construction uses edges with labels \((x,x+a,xa)\). Here is a direct bound on preserving that algebraic condition over the reals. Suppose that \(X,Y,Z\subset\mathbb R\) each have at most \(n\) elements. The number of triples \((x,y,z)\in X\times Y\times Z\) with \(z=x(y-x)\) is \(O(n^{11/6})\). Hence independent injective real labelings of the three vertex classes cannot preserve a positive quadratic number of edges with this equation. The bound concerns realizations that preserve the specified algebraic relation. [Finite-field construction, §2](https://arxiv.org/pdf/2010.14469#page=2)

Discard \(x=0\), which contributes at most \(n\) triples. Write \(N\) for the remaining number and \(d_z\) for the number with output \(z\). The sum of \(d_z^2\) counts ordered pairs with the same output. When their first coordinates \(x,u\) obey \(x=u\) or \(x=-u\), the second coordinates \(y,v\) must obey \(v=y\) or \(v=-y\), respectively. Together these cases contribute at most \(2N\).

For every other pair the shared-output equation becomes

\[
 v=r y+u(1-r^2), \qquad r=x/u,\qquad r\ne 1,-1.
\]

The line determines the ordered pair \((x,u)\). Its slope gives \(r\), and dividing its intercept by \(1-r^2\) gives \(u\). The remaining pairs therefore inject into incidences between at most \(n^2\) distinct lines and the at most \(n^2\) points of \(Y\times Y\). The Szemerédi–Trotter theorem bounds these by \(O(n^{8/3}+n^2)\). Since \(N\le n^2\), Cauchy–Schwarz gives \(N^2\le |Z|\sum_z d_z^2=O(n^{11/3})\). This proves the claim. [Szemerédi and Trotter, Theorem 1](https://trotter.math.gatech.edu/papers/38.pdf)

As an arithmetic check, take all three label sets equal to the integer interval from \(-12\) through \(12\). There are 185 triples before discarding \(x=0\). For the remainder, a direct count by output gives 1,480 ordered pairs. Enumerating the 528 distinct comparison lines gives 1,160 pairs with \(u\ne\pm x\), and the two exceptional cases supply the remaining 320. The proof above applies for every size.

A follow-up proves that dense partial multiplication tables in any group force one irreducible real cubic through all three marks on a positive fraction of the original triples. A second argument bounds four-point lines with bounded sets of division ratios directly and identifies a finite parallelogram whose frequency would suffice for the original conjecture. [Cubic capture](group-table-capture.md) · [Direct line bound and geometric test](projective-lift-bypass.md)
