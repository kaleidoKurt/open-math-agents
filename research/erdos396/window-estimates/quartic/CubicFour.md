# Four split fibers of a cubic

**Theorem.** For rational $A,B$ with $B\ne0$, the two polynomials $X^3-AX-B$ and $X^3-AX-3B$ cannot both split over the rationals. Repeated roots are allowed. Consequently a rational cubic cannot split at four levels in nonconstant arithmetic progression centered at its inflection value. This rules out one family of candidates for width four in Erdős 727. Four levels with a different center require a separate argument.

## Reduction to a rank-zero elliptic curve

Let $K=\mathbb Q(\sqrt{-3})$ and $\omega=(-1+\sqrt{-3})/2$. If the roots of the first cubic are $x,y,-x-y$, set $z=x-y\omega$. Direct expansion gives
$$
 z\bar z=A,\qquad z^3-\bar z^3=3\sqrt{-3}\,B.
$$
The second cubic supplies $z'$ with the same norm and three times the imaginary part of the cube. Put $u=z'/z$ and $v=-u z/\bar z$. Both have norm one. Subtract $3(z^3-\bar z^3)$ from $z'^3-\bar z'^3$ and multiply by $u^3/\bar z^3$. The resulting equation is
$$
                 u^3v^3-3(u^3+v^3)+1=0.                  \tag{1}
$$
If $u^3=1$ or $-1$, the imaginary part of $z'^3=u^3z^3$ equals plus or minus that of $z^3$, contradicting $B\ne0$. Equation (1) also shows that $v^3=\pm1$ forces $u^3=\mp1$. We may therefore assume that neither cube is $\pm1$.

Write
$$
     u=\frac{1+s\sqrt{-3}}{1-s\sqrt{-3}},\qquad
     v=\frac{1+t\sqrt{-3}}{1-t\sqrt{-3}}
$$
with $s,t\in\mathbb Q$. Every norm-one element other than $-1$ has this form, since the inverse formula is fixed by conjugation. Cubing sends the parameter $s$ to $3s(1-s^2)/(1-9s^2)$. The exceptional denominators correspond to a cube equal to $-1$, already excluded. In these coordinates (1) reads
$$
         54st(1-s^2)(1-t^2)+(1-9s^2)(1-9t^2)=0.        \tag{2}
$$
Let $w=st$ and $h=6w+1$. Equation (2) implies
$$
 (54w+9)(s^2+t^2)=54w^3+81w^2+54w+1.
$$
At $w=-1/6$ its right-hand side is $-6$, so $h\ne0$. Subtracting $2w$ from the formula for $s^2+t^2$ gives
$$
               36(s-t)^2=h^2-6h+33-24/h.               \tag{3}
$$
Thus $X=11-24/h, Y=-144(s-t)/h$ satisfy $Y^2=X^3-219X+1654$.

This is the short model of Cremona 54b3. Its rational group has rank zero and order nine. The eight affine points are $(-13,\pm48),(3,\pm32),(11,\pm24),(35,\pm192)$. Substitution verifies all eight, and the recorded group order proves the list complete. [Cremona 54b3, equation and Mordell–Weil group](https://www.lmfdb.org/EllipticCurve/Q/54b3/)

The formula for $X$ excludes 11. The remaining values give $h=1,3,-1$. For $h=1$, (2) gives $\{s,t\}=\{0,\pm1/3\}$. For $h=3$, (3) gives $st=1/3$ and $(s-t)^2=4/9$, so the unordered pair is $(1,1/3)$ or its negative. For $h=-1$ it gives $st=-1/3$ and $(s-t)^2=16/9$, so the pair is $(1,-1/3)$ or its negative. In every case $u^3=\pm1$, a contradiction. This proves the theorem. Subtracting a cubic’s inflection value and translating its input removes its constant and quadratic terms. Four split levels centered there would include $B$ and $3B$ for some $B\ne0$.

## A bound that also applies off center

For any rational cubic with four split rational fibers at levels in arithmetic progression, translate its input to the inflection point. Make it monic, then scale its roots by one common rational number so all twelve roots are integers with gcd one. The result is four cubics $X^3-AX-B_i$ with $B_i=B_0+iD$, for an integer $D>0$ after ordering the levels. Each triple of roots has the form $x,y,-x-y$, hence $A=x^2+xy+y^2$ and $B_i=-xy(x+y)$.

For a modulus $q$ and a fixed $A\bmod q$, enumerate the residues $B=-xy(x+y)\bmod q$ for all $x,y\bmod q$ with that $A$. Compute the gcd of $q$ and of all differences of four-term progressions in each such set, pooling the progressions over all classes of $A$. That gcd necessarily divides $D$. The calculation is finite and makes no assumption on the height or midpoint.

| $q$ | 16 | 9 | 5 | 7 | 11 | 13 | 17 | 19 | 23 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Required divisor of $D$ | 8 | 3 | 5 | 7 | 11 | 13 | 17 | 19 | 23 |

Consequently $892371480\mid D$. The discriminants give $27 B_i^2\le4A^3$, hence $16A^3\ge243D^2$ and $A\ge2295405$. Moreover, each prime $p\equiv2\pmod3$ dividing $A$ would divide both $x,y$ in every representation, contrary to the primitive normalization. If $9\mid A$, reducing $x^2+xy+y^2$ modulo 3 and then 9 gives the same contradiction at 3. Thus $A$ is a product of primes congruent to one modulo three and at most one factor of three. [Exact modular verifier and searches](cubic_fibers.py)

The verifier also tested all 65,536 squarefree norms obtained from the first fifteen primes congruent to one modulo three, with or without an extra factor of three. It generated 28,697,814 Eisenstein representations. Grouping by the mandatory difference left 535,068 residue groups containing at least four distinct values. None contained a primitive four-term progression. The largest norm tested this way was 115,919,550,583,197,955,255,551,981. This search covers a specified family of norms. The centered obstruction above holds at every height.

The Lean certificate derives the restriction on the two rational parameters from the tabulated list of possible elliptic-curve abscissas. It treats that list as a named hypothesis. [Algebraic certificate](CubicFiberObstruction.lean)
