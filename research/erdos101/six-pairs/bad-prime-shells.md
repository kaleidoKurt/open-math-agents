# Four-point lines that lose a mark modulo every small prime

There are rational planar \(n\)-point configurations, with \(n\to\infty\) and at most four points per line, and distinguished families of \(n^{2-o(1)}\) four-point lines with this property: simultaneously for every prime
\[
                      p\le c\,\frac{\log n}{(\log\log n)^3},
\]
no distinguished line can have its four marks reduced to four distinct residue points in characteristic \(p\), even after a separate change of projective coordinate on **each** line. This concerns reduction of this realization in a valued characteristic-zero field with residue characteristic \(p\). It does not exclude independent combinatorial labelings in characteristic \(p\).

The obstruction tests an attempted converse to the finite-field label bound: that density forces four distinct labels in some small characteristic by reducing the real coordinates. The examples put a limit on how far toward the near-quadratic range that argument can go. Their distinguished family has vanishing density. [Earlier upper bound for finite-field labelings](char3-lifts.md)

## A two-shell construction with a chosen parameter

We adapt the lattice-sphere construction of Solymosi and Stojaković. Fix integers \(t\ge2,\ d\ge2,\ m\ge2\). In the box \([m]^d=\{1,\dots,m\}^d\) choose a squared norm \(R\) attained by a set \(X\) of at least \(m^d/D\) points, where \(D=dm^2+1\). Among its unordered distinct pairs choose a positive squared distance \(s\) attained at least \(\binom{|X|}{2}/D\) times. Use all these pairs. [Solymosi and Stojaković, *Many collinear k-tuples with no k+1 collinear*](https://arxiv.org/abs/1107.0327)

Include all inner marks \(2x\) for \(x\in X\). For each selected pair \(x,y\), put \(u=x+y,\ v=x-y\), and add the two outer marks \(u-tv,u+tv\). The two inner marks on this line are \(u-v,u+v\). We have \(u\cdot v=0\), \(\|v\|^2=s\), and the two squared radii are
\[
                         4R,\qquad 4R+(t^2-1)s .
\]
They are distinct. A line meets each sphere in at most two points and each selected line has its own pair of inner marks. Thus the set has at most four per line, with at least \(E=\binom{|X|}{2}/D\) distinguished lines (the actual number is an integer). Every mark has integer coordinates of absolute value at most \(2tm\). A rational linear projection into the plane preserves distinctness and reflects collinearity of all triples in this finite set: avoid the finitely many proper algebraic conditions that would collapse a pair or a noncollinear triple. The projected size \(n\) satisfies
\[
                  m^d/D\le n\le(4tm+1)^d .
\]
This affine projection also preserves the four affine parameters \(-t,-1,1,t\).

## The local obstruction

For those parameters one ordering has cross-ratio \(k=(t+1)^2/(t-1)^2\). The two products in this ratio differ by \(4t\). If \(p\mid t\), the numerator and denominator are both \(1\) modulo \(p\), so \(k\) has residue \(1\). This is also true in every valued extension of residue characteristic \(p\). If four projective marks had distinct reductions, each pairwise homogeneous determinant of primitive representatives would reduce to a nonzero element. Their cross-ratio could then reduce to none of \(0,1,\infty\), by the determinant identity for \(1-k\). Projective reparametrization does not change \(k\). This rules out four distinct reductions even when the coordinate and valued extension are chosen separately for every carrier. [Checked polynomial identities](FourthRatio.lean)

For a growing prime range, let \(P\) tend through positive integers, take \(d=\lceil\log P\rceil\), \(t=P!\), and \(m=t^d\). Then
\[
       \log n=\Theta(d^2\log t)=\Theta(P(\log P)^3).
\]
Indeed \(\log D=O(\log d+2\log m)\), and \(\log(P!)=\Theta(P\log P)\) follows from the largest \(P/2\) factors. The degree and distance pigeonholes give
\[
        \log(n^2/E)=O(d\log(5t)+\log D)=O(d\log t)
                     =O(\log n/\log\log n).
\]
All primes up to \(P\) divide \(t\), proving the claimed size and range. For a *fixed* finite prime set one can instead fix \(t\) divisible by those primes and take \(m=2^d\); this gives \(E\ge n^2\exp(-O_t(\sqrt{\log n}))\).

There are two ways to see the limitations of these examples. First, with the original affine projection the line triples have genuine additive labels: if \(a=u-v,\ b=u+v,\ c=u+tv\), then \((1-t)a+(1+t)b=2c\). The coefficient \(t\) is common to every distinguished line in a given example. Each of the three label families is injective on its role. In particular these are obstructions to modular extraction, while allowing the group labels sought for the cubic. Second, to arrange explicitly that the distinguished fraction tends to zero independently of any quantitative uniformity in \(t\), add \(\lceil\exp(\sqrt{\log n})n\rceil\) generic rational points. Choose them successively off every line determined by earlier pairs, so no new four-point line is introduced. The new size \(N=n^{1+o(1)}\) preserves both exponent estimates and the prime range, and even the fraction of *all* four-point lines tends to zero, since before padding there were at most \(n(n-1)/12\). For the stated growing-range rate, \(\sqrt{\log n}=O(\log n/\log\log n)\).

Finally, in every projective plane chart almost all of the distinguished carriers evade any one fixed-rank multiplicative group as a source of three abscissae. Their cross-ratio is fixed within the configuration, and the [arithmetic line bound](multiplicative-abscissae.md) permits only \(\exp(O(r+1))n\) carriers at rank \(r\). This holds uniformly even when the chart and group depend on the example. Simultaneous failure of these two sources of labels at \(n^{2-o(1)}\) leaves open what fixed positive density forces.
