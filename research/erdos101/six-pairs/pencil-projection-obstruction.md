# Few matches between two pencils on the four-point lines through each mark

For arbitrarily large \(n\), a real projective plane set of \(n\) marks with at most four on a line has at least \(n^2\exp(-C\sqrt{\log n})\) four-point lines and the following property. At **each** marked point \(o\), choose \(k\) projectivities between pencils of lines. Each projectivity may have its own two distinct centers \(p,q\), anywhere in the plane. A four-point line through \(o\) qualifies if it has two distinct marks \(u,v\), both different from \(o\), for which one chosen projectivity sends the line \(pu\) to the line \(qv\). The rays used in a match must be defined. The number of qualifying lines, summed over all \(n\) anchors, is at most
\[
                    k n\exp(C'\sqrt{\log n}).
\]
The centers and projectivities may be chosen after seeing the configuration. The bound holds in every projective frame. It also applies to a single pencil acting on itself whenever its center differs from the anchor or its action is nonidentity. The identity on the anchor's own pencil matches every line through that anchor. The many four-point lines supplied by the construction retain the cross-ratio of four consecutive terms of an arithmetic progression.

## A finite projection theorem

Let \(S\subset\mathbb P(V)\) be a finite set in a real projective space. Write \(M_7(S)\) for the largest number of its points in a projective flat of dimension at most seven. A nonempty Zariski-open set of linear projections \(\pi:V\to\mathbb R^3\) preserves distinct points and both preserves and reflects collinearity of all marked triples, with the following additional property.

Choose an anchor \(O\in S\), two distinct plane points \(p,q\), and a projectivity \(g\) from the pencil at \(p\) to the pencil at \(q\). Consider all ordered pairs of distinct nonanchor marks \(X,Y\in S\) on a line through \(O\) for which \(g(p\pi X)=q\pi Y\). All such \(X,Y\) lie in **one** projective flat through \(O\) of dimension at most seven. In particular, one map can account for at most \(M_7(S)\) distinct lines through the projected anchor, even when a single off-diagonal pair suffices on each line. Here and below, a projected letter in a pencil denotes its projective point.

To see this, let \(W=\mathbb R^3\). A pencil projectivity has a rank-two matrix \(M\) such that, for homogeneous representatives \(u,v\) of points distinct from their respective centers,
\[
                     g(pu)=qv\quad\Longleftrightarrow\quad v^{\mathsf T} M u=0.
\]
Indeed \(g\) is induced by an isomorphism \(W/\langle p\rangle\to W/\langle q\rangle\). Pair its value at the class of \(u\) with the class of \(v\) using a nonzero alternating form on the two-dimensional target quotient. The right kernel of \(M\) is \(\langle p\rangle\) and the left kernel is \(\langle q\rangle\).

Fix representatives for the source marks. For any three distinct collinear \(O,X,Y\), a representative for \(Y\) can be written \(X+tO\) with \(t\ne0\). Put \(x=\pi X\) and \(o=\pi O\). A successful match gives the linear constraint on the nine entries of \(M\)
\[
                 x^{\mathsf T}Mx+t\,o^{\mathsf T}Mx=0.
\]
For fixed \(o\ne0\) and \(t\ne0\), let \(x\) vary over \(W\). These linear functionals span precisely the eight-dimensional space of functionals vanishing at the skew matrix \([o]_\times\) representing the cross product with \(o\). In fact, if \(M\) satisfies all the constraints, replacing \(x\) by \(s x\) and comparing the coefficients of \(s^2\) and \(s\) shows that \(M\) is skew and \(o^{\mathsf T}M=0\). Every skew three-by-three matrix has the form \([w]_\times\), and the last condition forces \(w\) to be a multiple of \(o\). Conversely every such matrix satisfies all the constraints. In particular the eight-dimensional space is the same for every nonzero \(t\).

Prescribe eight pairs \(X_i,Y_i\) on lines through \(O\) for which \(O,X_1,\ldots,X_8\) are linearly independent as representatives. Fix a nonzero projected vector \(o\). The eight vectors \(\pi X_i\) can be assigned arbitrarily while keeping \(\pi O=o\). For their eight prescribed values \(t_i\), choose these vectors in succession so each new functional is outside the span of the preceding ones. The equality of the eight-dimensional spans makes each step possible. Thus some eight-by-eight minor of the constraint matrix is a nonzero polynomial in the entries of \(\pi\). Require such a minor to be nonzero for each of the finitely many anchor and pair prescriptions. Require also that every independent source list of length at most three remains independent. All these requirements hold simultaneously on a nonempty Zariski-open set, since the product of finitely many nonzero real polynomials is nonzero. Rational projections are available for a rational source.

For such a projection, eight successful inputs independent modulo \(O\) would force \(M\) to be a multiple of \([o]_\times\). Its two kernels would have the same projective point, contradicting \(p\ne q\). Even with coincident centers this matrix specifies precisely the identity projectivity at \(o\), since its bilinear equation says that \(o,u,v\) are collinear. For every other map, the successful inputs therefore span dimension at most seven modulo \(O\). Adjoining \(O\) gives the asserted projective flat. Each partner \(Y\) is on the line \(OX\), so the flat contains the partners as well.

## Arbitrary correspondences between triples of the four marks

Assume that \(S\) has at most four marks on a line and the two centers are distinct. A match may now use any three marks as inputs and any three as outputs on the same four-point line through \(o\), in any orders. Require three distinct rays in each pencil. A map accounts for at most \(M_7(S)+10\) such lines per anchor. The theorem covers every line with an off-diagonal pair avoiding \(o\). A match from \(o\) to a different mark puts its target on one specified ray of the target pencil. The cap allows at most four targets, each determining one line through \(o\). Reversing the projectivity gives the same bound for a match to \(o\) from a different mark.

If all three matches fix their physical marks, those marks satisfy \(x^{\mathsf T}Mx=0\). This is a nonzero quadratic because a skew matrix has equal left and right kernels. Its restriction to a line with three distinct zeros vanishes identically, so that line is a component. A nonzero quadratic has at most two distinct line components. A carrier through either pencil center cannot supply three distinct rays in that pencil. All of these counts are intrinsic to the two pencils.

## Applying the bound to the integer shells

In the affine chart \([1:s]\), let \(S\subset\mathbb Z^d\cap[-B,B]^d\), with \(B\) an integer. An affine flat of dimension \(j\le7\) admits an injective restriction of some projection onto \(j\) coordinate axes. Choose \(j\) independent coordinate functionals on its direction space. Every projective flat meeting the affine chart cuts out an affine flat there, so
\[
                         M_7(S)\le (2B+1)^7.
\]

Here is the two-shell specialization that gives the required sizes. Take \(m=2^d\). Among the points of \(\{-m,\ldots,m\}^d\), pick one value \(a\) of the squared norm with at least \(N=(2m+1)^d/(dm^2+1)\) points. Among their unordered pairs of distinct points, pick one dot product \(c\) occurring at least \(N(N-1)/(2(2dm^2+1))\) times. For each such pair \(x,y\), retain
\[
                             2x-y,\quad x,\quad y,\quad 2y-x.
\]
Use the chosen inner-shell points and all the displayed outer points as \(S\). The outer points have squared norm \(5a-4c>a\) since \(x\ne y\), and all coordinates lie in \([-3m,3m]\). Each real line meets the two spheres in at most four points. The pair of inner points determines a distinct four-point carrier because a line meets the inner sphere in at most two points. This is the sphere construction of Solymosi and Stojaković in its arithmetic-progression case. [Original construction, Theorem 1 and proof for even \(k\)](https://arxiv.org/pdf/1107.0327#page=3)

Writing \(n=|S|\), we have \(N\le n\le(6m+1)^d\), so \(\log n=\Theta(d^2)\). The lower bound for the chosen pairs divided by \(n^2\) is at least \(\exp(-O(d))\), since \((2m+1)/(6m+1)>1/3\) and \(m=2^d\). The projected marks have the same four-point carriers, and restriction of the projection to each such line is a projective isomorphism onto its image. Thus the designated quadruples retain their arithmetic-progression cross-ratio. With \(B=3m\), summing \(k(2B+1)^7\) over the \(n\) marked anchors gives the claimed bound.

The density supplied here is \(\exp(-C\sqrt{\log n})\), which tends to zero. If the density of **all** four-point lines is required to tend to zero as well, adjoin \(dn\) generic plane points successively, each off every line determined by two earlier marks. This adds no collinear triple and preserves every original four-point carrier and its trace. The total four-line density is then \(O(d^{-2})\), while the original lower bound still has the form \(n'^2\exp(-O(\sqrt{\log n'}))\) in the enlarged size \(n'=(d+1)n\). The new anchors lie on no four-point carrier. The question of forcing coherent pencil matches from a fixed positive four-line density remains open.
