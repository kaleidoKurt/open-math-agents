# Short lattice vectors force growth at the root radius

Let \(\Lambda\) be any Euclidean lattice. Suppose \(P\subseteq\Lambda\cap B(s)\) contains \(h\) different vectors whose pairwise distances are at least \(s/C\), where \(s>0\) and \(C\ge1\) is fixed. Write \(D=\dim\operatorname{span}_{\mathbb R}P\) and fix \(\kappa>0\). For all sufficiently large \(h\), depending only on \(C,\kappa\),

\[
 \log |\Lambda\cap B(\kappa\sqrt D\,s)|
      \ \ge\ c_{C,\kappa}(\log h)\log\log h.                 \tag{1}
\]

In particular any lattice with \(e^{ad}\) vectors within a fixed multiple of its minimum vector length has \(\exp(\Omega_{a,C,\kappa}(d\log d))\) points in the ball of radius \(\kappa\sqrt d\,s\), if \(d\) is the lattice rank. A lattice can have any covolume in directions perpendicular to the short vectors. The proof finds the large count inside their span. The separated-set statement also permits other, much shorter vectors in the lattice.

### Reverse Minkowski input

Regev and Stephens-Davidowitz proved that if every nonzero sublattice of a \(j\)-dimensional Euclidean lattice \(\Gamma\) has normalized covolume at least 1, then \(\sum_{x\in\Gamma}\exp(-\pi t_j^2\|x\|^2)\le3/2\), with \(t_j=10(\log j+2)\). The normalized covolume of a rank-\(q\) sublattice is its covolume in its real span to the power \(1/q\). [Regev and Stephens-Davidowitz, *A reverse Minkowski theorem*, Theorem 1.2, Annals of Mathematics 199 (2024)](https://annals.math.princeton.edu/2024/199-1/p01)

Here is the precise consequence used. Set \(k=\log h\) and \(T_D=10(\log D+2)\). In any quotient lattice of dimension \(1\le j\le D\) with at least \(e^{k/2}\) points of norm at most \(s\), there is a nonzero sublattice of normalized covolume less than

\[
                     b=\frac{2\sqrt\pi\,T_D s}{\sqrt k}                 \tag{2}
\]

whenever \(k>4\log(3/2)\). Otherwise rescale the lattice by \(1/b\). All sublattices of the rescaled lattice have normalized covolume at least 1. Its Gaussian sum with \(t_j\) is at least \(e^{k/2}\exp(-\pi T_D^2s^2/b^2)=e^{k/4}>3/2\), contradicting the cited theorem. This application does not assume a lower bound on the shortest vector of the quotient.

### Accumulating small determinants in independent directions

Replace the ambient lattice by \(\Gamma=\Lambda\cap\operatorname{span}_{\mathbb R}P\), of rank \(D\). Put \(q=1+2C\). Every affine \(r\)-flat contains at most \(q^r\) points of \(P\). Its intersection with \(B(s)\) lies in an \(r\)-ball of radius \(s\) in the flat, while the \(r\)-balls of radius \(s/(2C)\) about the selected points have disjoint interiors. The same bound for \(r=0\) is immediate. In particular \(h\le q^D\).

Start with \(V=0\). Maintain that \(V\) is spanned by lattice vectors and \(\det(\Gamma\cap V)\le b^{\dim V}\). In rank zero use covolume 1. When \(r=\dim V<k/(2\log q)\), project orthogonally onto \(V^\perp\) inside \(\operatorname{span}P\). Each fiber on \(P\) has at most \(q^r\) members, so the projected lattice contains at least \(h/q^r\ge e^{k/2}\) distinct points of norm at most \(s\). The projected lattice is discrete because \(V\) is spanned by lattice vectors. It has positive rank since \(r<k/(2\log q)\le D/2\).

Select a projected sublattice supplied by (2), and saturate it in its span \(W\) if needed. This can only lower its covolume. Replace \(V\) by \(V'=V\oplus W\). The full inverse image of that saturated lattice in \(\Gamma\) is \(\Gamma\cap V'\). Its covolume is the product of the covolumes of \(\Gamma\cap V\) and the saturated projected lattice. To verify this identity, take a basis of the former and lift a basis of the latter. Together they are a lattice basis of the inverse image. In coordinates adapted to \(V\oplus W\), the basis matrix is block upper triangular. Thus \(\det(\Gamma\cap V')\le b^{\dim V'}\). Each step increases the rank, so the procedure reaches some \(V\) with

\[
         r=\dim V\ge k/(2\log q),\qquad \det(\Gamma\cap V)^{1/r}\le b.        \tag{3}
\]

Extracting a single dense projected sublattice would not establish this rank bound. The separation condition controls how many of the original vectors can disappear on each successive projection.

### Counting the larger ball

For an \(r\)-dimensional lattice \(M\) and \(R>0\) one has \(|M\cap B(R)|\ge(R/\sqrt r)^r/\det M\). Indeed the mean number of lattice points in a translate of \(B(R/2)\), averaged over a fundamental region, is its volume divided by \(\det M\). That ball contains a cube of side \(R/\sqrt r\). In a translate with at least the mean number of points, subtract any one of its lattice points from all the others, including itself. The resulting distinct vectors belong to \(M\cap B(R)\).

First suppose \(D\le k^2\). Use (3) in the preceding count, with \(R=\kappa\sqrt D\,s\). Since \(r\le D\),

\[
 |\Lambda\cap B(R)|\ \ge\
 \left(\frac{\kappa\sqrt k}{2\sqrt\pi\, T_D}\right)^r
 \ \ge\ \left(\frac{\kappa\sqrt k}{20\sqrt\pi(2\log k+2)}\right)^r .
\]

For sufficiently large \(k\), the logarithm of the last base is at least \(\tfrac14\log k\). Equation (3) gives (1).

If \(D>k^2\), take \(\ell=\lfloor\min(1,\kappa^2/2)D\rfloor\) linearly independent vectors \(p_i\in P\). Their \(2^\ell\) signed sums are all distinct. For independent uniform signs, the expected squared norm of a sum is \(\sum_i\|p_i\|^2\le\ell s^2\le\kappa^2 D s^2/2\). At least half the sums therefore belong to \(B(R)\). Their logarithmic count is \(\Omega_\kappa(D)\), which implies (1) when \(D>k^2\).

### What this rules out in the four-spoke construction

For the existing sign-vector construction, the shifts have length \(\sqrt d\), the lattice minimum is at least \(\sqrt d/10\), and the ball used to supply roots has radius between \(d\) and \(2d\). Its construction attains \(h=\exp(\Omega(\log n/\log\log n))\) popular shifts and as many heavy marked pairs at fixed density. [Sign-lattice construction](popular-translations-sign-lattice.md)

If a proposed variant takes an arbitrary skew lattice with comparable separation, uses a ball of radius at least a fixed multiple of \(\sqrt D\,s\), and retains a positive fixed power of the central lattice-ball count as its ambient number \(n\) of points, (1) yields \(h\le\exp(O_{C,\kappa}(\log n/\log\log n))\), with the inverse retained-power exponent included in the constant. It also suffices to retain the ball count divided by \(h^{O(1)}\). This excludes a polynomial number of shifts from a high-covolume choice or an exponential kissing number under those assumptions.

Equation (1) counts the origin-centered lattice ball. For an arbitrary coset, a ball of radius \(2R\) around zero which contains a coset point of norm at most \(R\) contains at least \(|\Lambda\cap B(R)|\) coset points by translation. Passing to one thin shell or an arbitrary retained subset needs a separate lower bound on its size. Equation (1) alone gives no lower bound on the occupancy of a specified thin shell or on an arbitrary root pool, and does not settle the unrestricted logarithmic geometric residual.
