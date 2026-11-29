# The final vertex in a closing quadrilateral

The proposed R4.H1 statement holds with \(M=16d^5\). For every fixed ordered pair \(v=(y,y')\) and fixed \(w\), at most \(M\) choices of \(t=w'\) can have more than \(M\) common ordered neighbors. This is a written proof for the exact Lean declaration at commit \(\mathtt{28bf022}\). The revised H2 now asks for a bound for each pair of distinct starting points. The monodromy argument for this version also gives an explicit polynomial bound. [Revised rarity theorem](uniform-rarity.md) [Two-center proof](curve-overlap.md) · [Exact R4 source, lines 20–31](https://github.com/Jwolf52/open-math-agents/blob/28bf022a405f60dddfc0a7581ee5857517185910/reductions/Erdos101.erdos_101.R1.H2.R1.H1.R2.H1.R1.H2.R4.lean#L20-L31) · [Proposed reduction](https://github.com/lefttosolve2/open-math-agents/pull/103240)

## Five moving points and four line tests

Let \(m=\deg F\), where \(4\le m\le d\). Write \(C=Z_{\mathbb C}(F)\) for the affine complex plane curve after extending the real coefficients. It contains no complex line. Indeed, a line contained in \(C\) gives a linear factor \(L\) of \(F\), by substituting coordinates taking that line to a coordinate axis. Normalize a nonzero coefficient of \(L\) to one. If \(\bar L=L\), this gives a real linear factor. Otherwise \(L\bar L\) divides \(F\), since its two factors are nonassociate primes. Both the product and the quotient have real coefficients by conjugation and uniqueness of the quotient. Either case contradicts real irreducibility in degree \(m\ge4\). The proof allows \(C\) to be reducible over \(\mathbb C\).

Fix the real marks \(y,y',w\). A common ordered neighbor \(u=(a,b)\) in the Lean filter has a witness \(z\in S\) for \(Q(S,u,v)\) and a witness \(s\in S\) for \(Q(S,u,(w,t))\). Work in the ten scalar coordinates of the five plane points \((z,a,b,s,t)\). Impose all five equations putting these points in \(C\), and the four determinant equations

\[
   [y,z,a]=[y',z,b]=[w,a,s]=[b,s,t]=0,
   \qquad [p,q,r]=\det(q-p,r-p).
\]

Call the affine algebraic set cut out by these nine equations \(Z\). Retain the open subset \(X\) where \(z\ne y,\ z\ne y',\ a\ne w,\ s\ne b\). Each of these four exclusions is an explicit conjunct of one of the two instances of \(Q\). The remaining requirements of \(Q\), membership in \(S\), and \(w\ne t\) only reduce the set being bounded. In particular, complex points and both witnesses agreeing are allowed in this upper bound.

For fixed \(z\in C\), there are at most \(m\) choices of \(a\) on \(yz\) and \(m\) of \(b\) on \(y'z\). After fixing them there are at most \(m\) choices of \(s\) on \(wa\), and then at most \(m\) of \(t\) on \(bs\). The four excluded diagonals ensure each of these is a genuine line. Restricting \(F\) to that line gives a nonzero univariate polynomial of degree at most \(m\). Thus the projection \(X\to C\) to \(z\) has finite fibers of size at most \(m^4\). By the dimension-of-fibers theorem, every irreducible component of \(Z\) meeting \(X\) has dimension at most one. More explicitly, \(X\) meets each such component in a nonempty open subset of the same dimension, and this subset has finite fibers over an image of dimension at most one. [Dimension of fibers](https://stacks.math.columbia.edu/tag/05F6)

## A single bound for both counts

The sum of the degrees of the irreducible components of \(Z\), including components of different dimensions, is at most

\[
                       m^5\,2^4 \ \le\ 16d^5=M.
\]

This is affine Bézout applied successively to the five curve equations and four determinants, whose total degrees are at most \(m\) and two, respectively. At any intersection step a component contained in the new hypersurface keeps its previous degree. On every other component the sum of the resulting degrees is at most the old degree times the hypersurface degree. Discarding duplicate components or ones contained in a larger component can only lower this sum. Discard all components of \(Z\) that miss \(X\). [Heintz, affine Bézout inequality](https://doi.org/10.1016/0304-3975(83)90002-6)

Among the remaining components consider those on which \(t\) is constant, including all zero-dimensional components. Their constant values form a set \(T_0\) of at most \(M\) points because every nonempty component has degree at least one. On any other remaining component \(D\), at least one of the two scalar coordinates of \(t\) is nonconstant. For any prescribed \(t_*\), the hyperplane setting that particular coordinate to the corresponding coordinate of \(t_*\) does not contain \(D\). Since \(D\) is a curve, it meets the hyperplane in at most \(\deg D\) distinct affine points. The coordinate may be chosen separately on each component.

For \(t_*\notin T_0\) these bounds sum to at most \(M\) points of \(X\) with \(t=t_*\). Project this fiber to \((a,b)\). Every ordered neighbor counted by the original two \(Q\) predicates has at least one lift, so the number of distinct ordered neighbors is also at most \(M\). Consequently the filter with strictly more than \(M\) overlaps contains only elements of \(T_0\) and has cardinality at most \(M\), exactly as required. The proof uses neither the cap-four condition nor a monodromy theorem. It works for any complex plane curve without a line component, with a bound in its degree.

## Constant lines and constant vertices

One can rule out a constant *last secant line* by an elementary check with the actual finite hypotheses. Suppose \(bs\) equals a prescribed line \(\ell\). There are at most four choices of \(b\in S\cap\ell\). Since \(b\ne y'\), the first \(Q\) test leaves at most two other marks \(z\) on \(by'\). Since \(z\ne y\), it leaves at most two other choices of \(a\) on \(yz\). This accounts for at most 16 distinct ordered pairs \((a,b)\), independently of the degree.

A constant *final vertex* can receive arbitrarily many ordered neighbors under every hypothesis of H1. Take the real quartic graph \(Y=f(X)\) with

\[
          f(X)=(X^2-1)(X^2-4),\qquad
          y=w=(-2,0),\qquad y'=t=(2,0).
\]

Its defining polynomial \(Y-f(X)\) is irreducible over the reals and has total degree exactly four. A nonvertical line meets this graph in at most four points and a vertical line in one. For any \(-1<r<-99/100\), put \(z=(r,f(r))\). The lines \(yz\) and \(y'z\) are distinct since \(f(r)\ne0\). Each has a further intersection with the graph whose first coordinate is in \((3/4,5/4)\). Indeed \(f(3/4)=385/256\) and \(f(5/4)=-351/256\). On this interval the absolute height of either secant is less than one, since \(|f(r)|<0.061\), both distances of \(r\) from \(-2,2\) exceed one, and both horizontal displacements are at most \(13/4\). The intermediate value theorem gives the claimed intersections. Choose \(a\) from the first line and \(b\) from the second. All exclusions in both \(Q\) predicates hold with \(s=z\). Distinct choices of \(z\) produce distinct ordered pairs, since the pair recovers \(z\) as the unique intersection of \(ya\) and \(y'b\). Put arbitrarily many such choices and their witnesses into a finite set \(S\) along with the two endpoints. Thus the exceptional constant vertices allowed by H1 genuinely occur.

As a finite arithmetic check, all 200 endpoint sign tests for the two secants and the 100 rational parameters \(r=-1+k/10001\), \(1\le k\le100\), passed using exact fractions. The common-neighbor construction for arbitrary finite sizes follows from the interval argument.

## Lean status

The proposed reduction's parent handles the off-diagonal combinatorics. It does not supply the effective degree bound for this incidence variety. The local Mathlib checkout contains results on quasi-finite morphisms and univariate resultants. A source search did not locate a theorem giving the required mixed-dimensional affine degree bound, a ready-made effective real cell decomposition, or a direct bridge from either to the finite filter in H1. The counting after such a bound is short. The algebraic part is the main formalization dependency. This note provides no kernel-checked proof of R4.H1. [Exact parent source](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos101.erdos_101.R1.H2.R1.H1.R2.H1.R1.lean)
