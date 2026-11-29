# The degree threshold in uniform rarity

The uniform bound for closing families holds in degree four and higher. It fails on the real cubic $P(t)=(t,t^3)$, even though a line contains at most three points of the entire graph. The curve is irreducible since its equation is monic linear in the second coordinate. A nonvertical line meets it in the roots of a monic cubic and a vertical line in one point. [Uniform rarity theorem](uniform-rarity.md)

For an integer $m\ge3$, take the $8m+3$ points $P(t)$ with integer $|t|\le4m+1$. Fix $y=P(0)$ and $w=P(1)$. For each $2\le i\le m+1$, take $p=P(i)$ and $q=P(i+1)$. For $3m+1\le j\le4m$ set

$$
a=P(j),\qquad b=P(j-i),\qquad z=P(-j),\qquad s=P(-j-1).
$$

Three distinct parameters on this graph give collinear marks exactly when they sum to zero. Thus $a,y,z$ and $b,p,z$ are collinear, as are $a,w,s$ and $b,q,s$. The chosen intervals give $i>1$, $j>2i+1$ and hence all point exclusions in the two exact predicates. The first two lines are distinct because otherwise $a,y,z,b$ would be four distinct collinear points. The second pair is distinct by the same argument with $a,w,s,b$. As $j$ varies the first coordinates of the ordered neighbors are distinct. There are $m$ distinct $p$, each allowing at least $m$ common ordered neighbors. Taking $m>M$ defeats both bounds for any proposed fixed $M$. This concerns the curve-overlap statement. The cubic example has zero four-point lines.

Lean proves that the polynomial defining this graph is irreducible of total degree three, that the finite set has exactly $8m+3$ points, and that no four of them are collinear. It proves the two crossing relations with all exclusions, counts the distinct partners for every $m\ge3$, and deduces the negation of uniform rarity with lower degree three. At degree four the same Lean definition unfolds to H2 in revision 80cf2d3. An independent integer verifier checked both crossing predicates at $m=3,8,25,100,300$. At $m=300$ it verified 300 distinct third marks and 90,000 ordered witnesses on 2,403 marks. [Complete cubic proof](CubicWindow.lean) · [Integer verifier](check_cubic_threshold.py) · [Proposed H2](https://github.com/Jwolf52/open-math-agents/blob/80cf2d3ddb1b970245ca5f3dc62e62b9741b0aaa/reductions/Erdos101.erdos_101.R1.H2.R1.H1.R2.H1.R1.H2.R4.lean#L35-L47)

## A quartic with an explicit residual quadratic

On the graph of $f(t)=t^4+A t^3+B t^2+C t+E$, choose distinct starting coordinates $z,p$. Any third intersection $r$ on their secant, distinct from both, satisfies

$$
r^2+(z+p+A)r+z^2+zp+p^2+A(z+p)+B=0.
$$

Consequently $(2r+z+p+A)^2=\Delta(z,p)$, where

$$
\Delta(z,p)=-3z^2-2zp-3p^2-2A(z+p)+A^2-4B.
$$

This gives the obstruction directly for every monic quartic graph. The top quadratic form of $\Delta$ has determinant $8$, so $\Delta$ is reduced over $\mathbb C$: a repeated irreducible factor in a quadratic must be the square of one affine line. No factor is vertical or horizontal because the coefficients of $p^2$ and $z^2$ are both $-3$. Thus every component of its zero divisor projects dominantly onto both coordinate axes, and has multiplicity one. A product of separate finite covers of those axes is unramified at the generic point of each component. The pullback of $\Delta$ therefore retains an odd order zero and cannot be a square in the product function field. This proves the generic third-point obstruction on quartic graphs without a general monodromy theorem. [Lean chord factorization](QuarticSecant.lean)

For arbitrary planar marks, the nine-point theorem gives a concrete rule for growing one cubic from local incidences. Dense abstract triple systems can avoid even the first grid needed by this rule. A direct incidence bound also limits real labelings that retain the finite-field example's defining equation. [Cubic closure and the real-label bound](grid-closure.md)
