# Superpolylogarithmically many heavy pairs at fixed density

There are absolute constants \(c>0\) and \(q_0\in\mathbb N\) and arbitrarily large real planar sets \(T\), with \(n=|T|\) and at most four points on every line, such that at least
\[
                 \exp\!\left(c\frac{\log n}{\log\log n}\right)
\]
distinct lines of \(T\) have the following properties. Each has four points and a designated pair of outer endpoints. The two endpoints have at least \(n/q_0\) common four-line neighbors in a single root set. All four points on every designated line lie in one set which is simultaneously radial from every root, meaning that different members lie on different lines through that root. In particular \(H_{q_0}(T)\) satisfies the displayed lower bound. All counted spokes use the same two affine division parameters.

The construction also gives two equal-size planar sets \(Q,C\), each of size \(N\) and with at most two points on any line, and at least \(\exp(c\log N/\log\log N)\) distinct shifts, themselves capped at two, with \(|(Q+p)\cap C|\ge\delta N\) for one absolute \(\delta>0\). One may place all three sets in the same plane with their union capped at three. This rules out a general fixed-power-of-logarithm upper bound for even a single fixed density. The designated shift count is \(N^{o(1)}\).

## A lattice with many sign vectors

Fix a sufficiently large integer \(d\) divisible by three. Bertrand's postulate gives a prime \(s\) between \(2^{d/3}\) and \(2^{d/3+1}\). For uniform \(a\in\mathbb F_s^d\), take
\[
   \Lambda=\{z\in\mathbb Z^d:a\cdot z=0\pmod s\},\qquad
   \mathcal E=\{1\}\times\{-1,1\}^{d-1},\qquad P=\mathcal E\cap\Lambda.
\]
We choose a realization with all three properties
\[
 \min_{v\in\Lambda\setminus\{0\}}\|v\|^2\ge d/100,\qquad
 |P|\ge 2^{d-2}/s,\qquad
 \frac1{|P|}\sum_{p\in P}(x\cdot p)^2\le2\|x\|^2\quad(x\in\mathbb R^d).
 \tag{1}
\]
Indeed the number of nonzero integer vectors of squared norm less than \(d/100\) is at most
\[
 \biggl(e^{.04}\sum_{j\in\mathbb Z}e^{-4j^2}\biggr)^d<1.09^d.
\]
The final inequality follows by summing \(2\sum_{j\ge1}e^{-4j}\). Every such vector is nonzero modulo \(s\), so the expected number in the kernel is at most \(1.09^d/s=o(1)\). For different sign vectors in \(\mathcal E\), their reductions modulo the odd prime \(s\) are linearly independent, since both have first coordinate one. The indicators of membership in the kernel are thus pairwise independent. Write \(\mu=2^{d-1}/s\). The count \(|P|\) has mean \(\mu\) and variance at most \(\mu\). For \(i\ne j\), the sum \(\sum_{p\in P}p_i p_j\) has mean zero and variance at most \(\mu\) by the same calculation. Chebyshev's inequality and a union bound show that, with probability \(1-O(d^4/\mu)\), the count is at least \(\mu/2\) and all off-diagonal sums have absolute value at most \(\mu/(2d)\). The normalized second-moment matrix has diagonal one and off-diagonal entries bounded by \(1/d\). Its operator norm is at most two. This proves (1). The selected kernel has index \(s\) since \(a\ne0\). Every \(p\in P\) has squared norm \(d\).

Set \(w=d/200\). For each integer \(j\ge0\), write \(S_j=\{x:jw\le\|x\|^2<(j+1)w\}\). The intersection of a single \(S_j\) and a single lattice coset meets any real line in at most two points. On each side of a line's closest point to the origin, the difference between squared norms of two distinct points on that side is at least their squared distance. Distinct points of a coset are at squared distance at least \(d/100>w\). Thus there is at most one on either side.

## Positive density for two translations at once

Let \(B(t)=\{x\in\mathbb Z^d:\|x\|\le t\}\) and \(b(t)=|B(t)|\). We may choose \(d\le R\le2d\) with
\[
                    b(R+12)\le K b(R),\qquad K=4^{24}.
\]
For instance, rounding each coordinate of \(z/4\) from \(z\in B(3d)\) to a nearest integer with a consistent tie rule gives a point of \(B(d)\) for \(d\ge4\), with at most \(4^d\) preimages. Multiply the \(\lfloor d/12\rfloor\) ratios over successive intervals of length 12 starting at \(d\). The product is at most \(4^d\), and \(\lfloor d/12\rfloor\ge d/24\) for large \(d\).

For every \(x\in B(R)\), at least half of the shifts have \(|x\cdot p|\le4d\), by (1) and \(R\le2d\). For each such pair and \(t\in\{1,2\}\),
\[
 \left|\|x+tp\|^2-\|x\|^2\right|
 =|2t\,x\cdot p+t^2d|\le20d.
\]
Both outputs lie in \(B(R+12)\), since \(R\ge d\). Their slab indices differ from the input index by at most \(4001\). All three vectors belong to the same lattice coset.

For a coset \(u\) and indices \(j,k,l\) with \(|k-j|,|l-j|\le4001\), put
\[
 Q_{u,j}=u\cap S_j\cap B(R),\quad W_{u,k}=u\cap S_k\cap B(R+12),\quad
 N_{u,j,k,l}=\max(|Q_{u,j}|,|W_{u,k}|,|W_{u,l}|).
\]
Only input indices \(0\le j\le800d\) are needed. Denote by \(E_{u,j,k,l}\) the number of \((x,p)\in Q_{u,j}\times P\) such that \(x+p\in W_{u,k}\) and \(x+2p\in W_{u,l}\). With \(L=8003\) and \(U=L^2(1+2K)\), summing over these bins gives
\[
 \sum E_{u,j,k,l}\ge |P|b(R)/2,\qquad
 \sum N_{u,j,k,l}\le L^2[b(R)+2b(R+12)]\le U b(R).
\]
There are at most \(B_*=s(800d+1)L^2\) bins. Those having \(N_{u,j,k,l}<b(R)/(4B_*)\) account for at most \(|P|b(R)/4\) matches, as each has \(E_{u,j,k,l}\le|P|N_{u,j,k,l}\). A remaining bin therefore supplies three fixed sets \(Q,W_1,W_2\), of maximum size \(N\), with
\[
 N\ge b(R)/(4B_*),\qquad
 E=|\{(x,p)\in Q\times P:x+p\in W_1,\ x+2p\in W_2\}|\ge |P|N/(4U).
 \tag{2}
\]
The three sets are capped at two by their common coset and respective slabs. Moreover \((c_1\sqrt d)^d\le N\le(c_2\sqrt d)^d\) for absolute positive \(c_1,c_2\). The cube \([-\lfloor\sqrt d\rfloor,\lfloor\sqrt d\rfloor]^d\) lies in \(B(d)\), and \(B_*\le e^{O(d)}\). For the upper bound, \(B(R+12)\subset B(3d)\) and
\[
 b(3d)\le e^{9d}\left(\sum_{j\in\mathbb Z}e^{-j^2/d}\right)^d
 \le e^{9d}(1+\sqrt{\pi d})^d.
\]

Let \(\theta=1/(8U)\). By (2), at least \(\theta|P|\) shifts have at least \(\theta N\) distinct common inputs for the two required outputs. Retain these shifts in \(P'\), and write \(h=|P'|\). Thus \(h=e^{\Omega(d)}\) and \(h\le 2^{d-1}\). Already \(Q,W_1,P'\) give the translation assertion. If the common ambient cap-three assertion is desired, put their copies at heights \(1,3,2\), respectively: \((1,x)+(2,p)=(3,x+p)\). Each layer is capped at two, and a line crossing layers has at most three intersections. A generic linear projection preserves the cap and the equalities. One may enlarge whichever of the two projected input/output sets is smaller to size \(N\) by generic planar points avoiding every existing pair-line, maintaining its individual cap-two, the joint cap-three and all designated matches. If both are smaller than \(N\), enlarge both by this same rule.

## Horizontal four-point lines and common roots

Call \(x,p\) incident when both matches in (2) hold. Let \(c(p,p')\) count common incident roots of \(p,p'\in P'\). Cauchy–Schwarz on the roots gives \(\sum_{p,p'}c(p,p')\ge\theta^2 N h^2\), since \(|Q|\le N\) and there are at least \(\theta Nh\) incidences. Diagonal pairs contribute at most \(Nh\). For large \(d\), at least \(\theta^2 h^2/8\) unordered distinct pairs have \(c(p,p')\ge\theta^2N/4\). Pigeonhole their dot products among the \(d+1\) possible integers \(-d,-d+2,\ldots,d\). Some fixed \(J<d\) supports a family \(F\) of at least \(\theta^2h^2/[8(d+1)]\) such pairs.

In \(\mathbb R\times\mathbb R^d\) take four heights, with these points:

* At height zero use \((0,x)\) for \(x\in Q\).
* At height \(1/2\) use \((1/2,w_1/2)\) for \(w_1\in W_1\).
* At height \(2/3\) use \((2/3,w_2/3)\) for \(w_2\in W_2\).
* At height one use \((1,p)\) for \(p\in P'\), together with both trisections of every pair in \(F\).

For an incident root/endpoint pair the two interior points of the joining line have coordinates \((x+p)/2\) and \((x+2p)/3\), respectively, so every designated spoke contains four points. Each of the lower three horizontal layers is capped at two. At height one all endpoints have squared norm \(d\), and all added points have squared norm \((5d+4J)/9<d\). A line meets these two concentric spheres in at most four points. A nonhorizontal line meets each of the four heights at most once. This proves the cap for the entire configuration.

Each pair in \(F\) determines a horizontal line whose complete trace consists of its two endpoints and two strict trisections. No two pairs yield the same line, since a line hits the outer sphere in at most two points. From any root at height zero, distinct points of the entire height-one layer are on distinct radial lines. Each designated endpoint pair has at least \(\theta^2N/4\) common four-line neighbors in \(Q\). The total size \(n\) satisfies \(N\le n\le3N+h+2|F|\le4N\) for large \(d\), using \(h^2\le4^d=o(N)\). Thus \(q_0=\lceil16/\theta^2\rceil\) suffices.

Finally choose a real linear map into the plane that is injective on this finite configuration and preserves the noncollinearity of every noncollinear triple. Such maps avoid finitely many proper algebraic zero sets in the coefficients: for each independent pair of difference vectors some linear map sends them to the coordinate basis. The map preserves all affine combinations, line traces and the radial conditions. The resulting planar set has \(H_{q_0}(T)\ge |F|=e^{\Omega(d)}\) and \(\log n=(d/2)\log d+O(d)\), proving the claim.
