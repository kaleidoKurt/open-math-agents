# Signed distance products on the original four-point lines

Let \(S\subset\mathbb R^2\) be a set of \(n\) marks with at most four on a line. At each marked point \(r\), choose a finite menu \(P_r\) of nonzero signed squared-length parameters. Write \(H=\sum_r|P_r|\). Count a line through \(r\) if two of its other marks \(u,v\) have
\[
                         (u-r)\mathbin{\cdot}(v-r)\in P_r.
\]
On a four-point line this allows any of the three unordered choices of partners. The signs distinguish neighbors on the same or opposite sides of \(r\). The total number \(E\) of ordered matched triples of distinct marks, including those on three-point lines, satisfies
\[
                        E\ll n+n^{11/10}H^{4/5}+n^{1/2}H.
\]
For one power at each mark this gives \(O(n^{19/10})\). Explaining \(\delta n^2\) original four-point lines requires \(H\gg_\delta n^{9/8}\) for large \(n\). These are bounds in the actual Euclidean plane and allow an independent menu at each point.

## Two inversions determine their possible centers

Identify the plane with \(\mathbb C\). For \(\rho\in P_r\), use the involution of the Riemann sphere
\[
                      I_{r,\rho}(z)=r+\rho/(\bar z-\bar r).
\]
It exchanges \(r\) and infinity. Two distinct marks \(u,v\ne r\) form one of the ordered matches exactly when \(I_{r,\rho}(u)=v\). Indeed, with \(v-r=t(u-r)\) for real \(t\), the unique parameter is \(t|u-r|^2\).

At each mark \(z\), count the incoming matches and denote their number by \(d_z\). Each map is an involution, so this is also the outgoing count. The number of two-step paths through the marked intermediates is \(\sum_z d_z^2\ge E^2/n\). Paths with the same center at both steps contribute at most \(2E\). From any intermediate \(z\) a fixed center \(r\ne z\) can take \(z\) to at most two other eligible marks on \(rz\), and each possible target determines the signed parameter.

For distinct centers \(r,s\), the product \(g=I_{r,\rho}I_{s,\sigma}\) is a holomorphic Möbius transformation. It is non-affine since \(g(\infty)=I_{r,\rho}(s)\) is finite. It preserves the Euclidean line \(rs\) as a generalized circle. Any invariant Euclidean line contains both \(a=g(\infty)\) and \(b=g^{-1}(\infty)\). If they differ, they determine the line. If they coincide, then \(g(z)=a+\gamma/(z-a)\) for \(\gamma\ne0\). A line through \(a\) of direction \(\theta\bmod\pi\) is preserved precisely when \(\gamma e^{-2i\theta}\) is real, giving two perpendicular possibilities. Hence at most two actual lines can hold the two centers of any given product. Each line contains at most four marks. For an ordered pair \(r,s\) on it, \(g(\infty)=I_{r,\rho}(s)\) determines \(\rho\), and \(I_{r,\rho}g\) determines the second inversion. There are at most 24 ordered factorizations, independently of \(H\).

The complex rich Möbius transformation bound gives at most \(C n^6/k^5\) transformations mapping \(k\ge3\) or more elements of \(S\) into \(S\). Summing their richness over any \(Q\) transformations, by integrating \(\min(Q,Cn^6/k^5)\) above \(k=3\), gives \(O(Q+n^{6/5}Q^{4/5})\). Use \(Q\le H^2\) for the products. For each factorization and starting mark, the intermediate is unique. Thus \(E^2/n\le2E+O(H^2+n^{6/5}H^{8/5})\), which proves the bounds. The argument also covers coincident images of infinity without assuming distinct poles. [Solymosi and Tardos, Theorem 4](https://doi.org/10.1145/1247069.1247111)

## What a fourth mark eliminates

On a fixed line take signed coordinates \(a,b,c\ne0\) of the three neighbors relative to \(r\), measured in units of a Euclidean unit vector. Their products \(ab,ac,bc\) are independent of the orientation used. If **all three** lie in the same prescribed multiplicative coset \(\lambda_r\Gamma_r\), then
\[
                      a^2=\frac{(ab)(ac)}{bc}\in\lambda_r\Gamma_r
\]
and likewise for \(b^2,c^2\). This removes the unknown distances and gives a pin-wise condition on three actual squared distances. The rank argument then covers the other marks by bounded-degree curves. With only \(ab,ac\) in the coset, the quotient gives \(b/c\in\Gamma_r\); their absolute scale remains free. For instance \(a=1/t,\ b=t,\ c=2t\), with \(t\) transcendental and \(\Gamma_r=\langle2\rangle\), realizes the first two products in the group while all three squared lengths lie outside it. [Three-pin curve argument](three-pin-arithmetic.md) · [Lean identities](StraightLineLabels.lean)
