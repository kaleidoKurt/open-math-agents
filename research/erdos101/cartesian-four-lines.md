# Four-point lines in Cartesian products

Let \(T_i\) be nonempty finite subsets of real vector spaces, of sizes \(n_i\), with at most four points on a line. Write \(L_i=L_4(T_i)\) for the number of four-point lines and \(N=\prod_i n_i\). Their Cartesian product has at most four points on any line, by projecting to a coordinate that varies. The finite formula below shows exactly why Cartesian powers of the sharp projective example cannot reach positive four-line density.

For each ordered pair \(x,y\) of distinct points of \(T_i\) on a four-point line, use affine coordinates taking \(x\) to 0 and \(y\) to 1 on that line. The remaining points have two real coordinates. Call their unordered pair \(\tau\), and let \(c_{i,\tau}\) count the ordered pairs with these coordinates. Take the union of the finite sets of parameters across all factors.

Each four-point line of the product provides twelve oriented endpoint pairs. In a coordinate where these endpoints differ, the two additional parameters must be \(\tau\) for that coordinate pair. In a constant coordinate, any one of the \(n_i\) points works. Conversely these choices give all four points on a product line whenever at least one coordinate varies. Consequently
\[
 12 L_4\left(\prod_i T_i\right)
  =\sum_\tau\left(\prod_i(n_i+c_{i,\tau})-N\right).                      \tag{1}
\]

## A bound independent of the affine parameters

A given line of \(T_i\) contributes at most two ordered pairs to any one \(\tau\). The affine bijections from \(\{0,1\}\cup\tau\) to its four marked points differ by permutations induced by affine maps of a real line. An increasing map fixes the two extremes, and a decreasing map exchanges them. The images of the extremes determine the map. Thus \(c_{i,\tau}\le 2 L_i\), while \(\sum_\tau c_{i,\tau}=12 L_i\).

Set \(U_i=2L_i\). Expand each product in (1) according to its nonconstant coordinates \(J\). For each nonempty \(J\), sum the weight at one coordinate and bound the individual weights in the others. This gives \(\sum_\tau\prod_{i\in J}c_{i,\tau}\le6\prod_{i\in J}U_i\), including when some \(U_i=0\). Hence
\[
 \frac{L_4(\prod_i T_i)}{N^2}
 \le \frac12\left[\prod_i\left(\frac1{n_i}+\frac{2L_i}{n_i^2}\right)-\frac1N\right]
 \le \frac12\left[\prod_i\left(\frac16+\frac{5}{6n_i}\right)-\frac1N\right].
\]
The last inequality uses \(12L_i\le n_i(n_i-1)\). Each factor with at least three points contributes less than \(1/2\) inside the last product. A factor of size two has \(L_i=0\), so its factor in the first bound equals \(1/2\). In particular \(2^h(2L_4+N)\le N^2\) when \(h\) factors have size at least two. Thus four-line density tends to zero as the number of such factors grows. The conclusion also holds for subsets of fixed positive relative size. Indeed a four-point line in a subset already has exactly four points in the full capped product. A generic projection to the real plane preserves all these finite line traces. [Checked finite sum bound](ProductPalettes.lean)

For \(T_i=\{0,1,2,3\}\), each of the six parameter pairs occurs twice. Equality gives \((6^d-4^d)/2\) four-point lines in the \(d\)-fold product. This recovers the cubic-grid calculation.

## The sharp projective example has no repeated affine parameters

In the rational construction with \(n=6m^2-3m+1\) points, use \(r=4m+1\) and the weights \(\alpha,\beta,\gamma\) of its orthogonal matrix. For the four-point line associated with \(a=A+\alpha i,\ b=B+\beta j,\ c=C+\gamma k\), its four horizontal coordinates are \(a,b,c,f\) translated by \(-(a+b+c)\), where \(f=\alpha a+\beta b+\gamma c\). The guards \(A,B,C\) can be chosen so that every one of the \(12m^3\) ordered endpoint pairs has a different \(\tau\). [Rational construction](sharp-noncentral-four-spokes.md)

Here is the extra genericity argument. First choose base values for which \(A,B,C,F=\alpha A+\beta B+\gamma C\) are distinct and do not form a centrally symmetric set. This involves only finitely many exclusions. For instance, \(F+A=B+C\) is not an identity since \((\alpha,\beta,\gamma)\ne(-1,1,1)\). The other possible pairings are excluded by the same coefficient test. Over the reals the only affine permutation of these four generic numbers is then the identity.

For a fixed identification of the four marks on two triples of indices, affine equivalence imposes polynomial relations in the guards, by cross-multiplication of differences. If these were identities, scale the three guards by the same parameter tending to infinity, leaving all integer offsets fixed. The limiting affine permutation of \(A,B,C,F\) must be the identity. The identification therefore uses the same label on both carriers. Write the differences of the offsets as \(\Delta a,\Delta b,\Delta c\). Affine equivalence of the first three marks requires
\[
       (\Delta b-\Delta a)(c-a)=(\Delta c-\Delta a)(b-a).
\]
As \(c-a\) and \(b-a\) have independent guard coordinates, this is an identity only when \(\Delta a=\Delta b=\Delta c\). Since \(\alpha/\beta=r>m\), the condition \(\alpha(i'-i)=\beta(j'-j)\) forces \(i'=i,j'=j\), and hence \(k'=k\). The identity identification on this single line fixes both ordered endpoints. All other identifications are excluded by avoiding finitely many nonzero polynomials. There are \(O(m^6)\) tests of bounded degree, so the polynomial-height rational choice of guards still works.

Equation (1) now gives the exact answer for every positive integer \(d\),
\[
             L_4(T^d)=m^3\big((n+1)^d-n^d\big).
\]
For \(m=2\), direct enumeration of every spanned line in the 361-point Cartesian square found all 312 predicted four-point lines. For \(m=9\), exact enumeration found 729 four-point lines, 81 designated centers in each of three classes, and 8,748 different parameter pairs at size 460. [Exact integer verifier](check_noncentral_four_spokes.py)

This rules out amplifying the sharp \(n^{3/2}\) construction to a positive-density counterexample by these products. General real configurations need not have a Cartesian-product representation by capped factors.

## Unequal fibres

Let \(S\) be any real cap-four set with \(N\) marks. Suppose an affine projection has image \(B\) of size \(b\), with at most \(K\) image points on a line for some fixed \(K\). The fibres may all be different. If \(b=o(N)\), the number of four-point lines of \(S\) with nonconstant projection is \(o(N^2)\). In particular, if also the largest fibre has \(o(N)\) marks, then the total number of four-point lines is \(o(N^2)\).

To see this, fix four distinct collinear image labels and order their fibre sizes \(a\le e\le f\le d\), breaking ties by any fixed ordering. Each lifted line is determined by points in its two smallest fibres, so there are at most \(ae\). For the three smallest fibres there is also a bound \(\eta(t)f^2\) whenever \(f>t\), uniformly in the labels, with \(\eta(t)\to0\). Their affine ratio is fixed, so the selected lifts must satisfy \(z=(1-\lambda)x+\lambda y\) for the same \(\lambda\ne0,1\). Each of these three fibres has size at most \(f\). If \(\delta f^2\) ordered pairs solved this equation, at least \(\delta f/2\) distinct translations by vectors \(\lambda y\) would each move at least \(\delta f/2\) points from the scaled first fibre into the third. The third fibre is cap-four, and the dimension-independent translation theorem precludes this for sufficiently large \(f\) in terms of \(\delta\) alone. [Checked translation theorem](RichTranslations.lean)

For \(f>t\), the number of lifts is at most \(\eta(t)f^2\le\eta(t)fd\). Charge this to the two largest fibres. A pair of image labels appears in at most \(\binom{K-2}{2}\) such quadruples, since it fixes their image line. For \(f\le t\), charge \(ae\) to the two smallest fibres, using the same multiplicity bound. The total mass in fibres of size at most \(t\) is at most \(tb\). Thus the nonconstant four-line count is at most
\[
 \tfrac12\binom{K-2}{2}\bigl((tb)^2+\eta(t)N^2\bigr)
\]
for \(K\ge4\). When \(K<4\) it is zero. Let \(t=\lfloor\sqrt{N/b}\rfloor\). The asserted limit follows. The number of lines contained in individual fibres of sizes \(w_i\) is at most \(\sum_i w_i(w_i-1)/12\).

If the original configurations in such a sequence had positive four-line density, some single fibre containing a fixed positive fraction of the points would itself have fixed positive four-line density. Indeed lines inside fibres smaller than \(\epsilon N\) contribute at most \(\epsilon N^2/12\). Among the remaining fibres use \(\sum_i w_i^2\le N^2\) to select one of positive density. The argument also applies to projective linear projections defined on the finite set. Choose a target hyperplane at infinity missing \(B\) and its pullback as the source hyperplane at infinity, so the projection is affine in these charts. In the original real plane a linear projection to lower dimension has collinear image. The estimate applies to genuine lifts and attempts to construct new examples over smaller sets of labels.
