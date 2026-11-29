# How large six separate witness sets can be on a single line

Let $T$ be a set of $n\ge4$ points in the real plane with at most four points on a line. On a specified four-point line $L$, a point off $L$ witnesses a pair if both lines joining it to the endpoints contain four points of $T$. Assume that no point off $L$ is joined in this way to three of its four marks.

**The exact maximum of the smallest of the six witness counts is $\lfloor(n-4)/6\rfloor$.** It is attained with integer coordinates for every $n\ge4$.

## Upper bound

An external point witnessing two different pairs would be joined to at least three marks of $L$. Thus the six sets are disjoint. Their sizes add to at most $n-4$.

## A configuration attaining the bound

Use the four base marks $P_i=(i,0)$ for $0\le i\le3$. Start with the base line and the four lines

\[
                 y=(i+1)(x-i).
\]

These five lines have ten distinct pairwise intersections. The six intersections off the base are $Z_{ij}=(i+j+1,(i+1)(j+1))$ for $i<j$. Each of the five lines contains four intersections. Any other line meets the five lines in at most five incidences, and each marked point on it uses two of those incidences. Consequently no other line contains even three marks. The point $Z_{ij}$ sees exactly $P_i,P_j$ on four-point lines.

We can add any number of copies of these six points while fixing the base marks. Use the integer affine maps

\[
                  F_t(x,y)=(x+t y,t^2y),\qquad t=1,2,\ldots .
\]

At each addition avoid all collinear triples using exterior points from both the new copy and earlier copies. For a new exterior point $(x,y)$, $y\ne0$, membership of $F_t(x,y)$ in any fixed old line imposes a nonzero polynomial of degree at most two in $t$. For an old exterior point $(X,Y)$, $Y\ne0$, lying on the image of the new secant $a x+b y+c=0$ would require

\[
                   (aX+c)t^2-aYt+bY=0 .
\]

This polynomial is nonzero. If $a\ne0$, its linear coefficient is nonzero. If $a=0$, its constant coefficient is nonzero. Coincidences with an old point exclude only finitely many further values. A positive integer $t$ avoiding all these finite sets exists at each stage. The base and the four lines supplied by each copy account for every four-point line.

Take $k=\lfloor(n-4)/6\rfloor$ copies. The exterior witnesses now partition the $6k$ exterior marks into six sets of size $k$. To reach size $n$, add at most five isolated integer points. At each addition the parabola $(x,x^2)$ has infinitely many integer points and each existing secant meets it at most twice. The added points create no collinear triple. This also covers $k=0$.

For example, at $n=6k+4$ with $k\ge4$ a single line meets the six thresholds with the fixed integer $q=7$, while no external point witnesses a native triple. With $q=6$ the disjointness inequality forces a witness to at least three marks. This theorem describes one line. The construction has $4k+1$ four-point lines in total, so its quadratic density tends to zero. The original problem requires controlling the number of qualifying lines simultaneously.

The [exact verifier](certify_grid_pools.py) constructs integer copies, enumerates every pair-spanned line, and compares all six witness sets. It also tests a square-grid construction independently. The [checked six-pair equivalence](../AllSixCriterion.lean) states the asymptotic target.
