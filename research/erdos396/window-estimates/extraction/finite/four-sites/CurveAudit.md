# Why the common split leaves the factor with discriminant 97 irreducible

Let \(A,B\) be rational with \(A\ne0\). If both \((At^2+B+6)^2-73\) and \((At^2+B-6)^2-73\) split into rational quadratics, then \((At^2+B)^2-97\) is irreducible in \(\mathbf Q[t]\). The factor \(m+1\) on the center-six construction is this polynomial divided by 12.

**Factor degrees and exceptional parameters.** None of the three quartics has a rational root, since such a root makes 73 or 97 a rational square. In a quadratic factorization, normalize both leading coefficients to \(A\). Comparing cubic and linear coefficients makes the two factors \(At^2\pm h t+c\), unless both are even. Two even factors give \((c-C)^2=D\) for \((At^2+C)^2-D\), which is impossible. The normalized equations are \(c^2=C^2-D\), \(h^2=2A(c-C)\). In particular the factors give nonzero \(R=C-c\) and nonzero \(h\). For \(R_\pm\) from the two common splits their ratio is a nonzero rational square. Choose \(R_+=qr,R_-=r/q\). The difference of the two constants gives \((q-q^{-1})(r-73/r)=24\), so \(q=1,-1\) are excluded. The variable \(u=(q-1)/(q+1)\) is well defined and avoids \(0,1,-1\).

**Elliptic map.** The sum of the two constants gives \(4B=(q+q^{-1})(r+73/r)\). Set \(x=u+u^{-1}\). Squaring and using the difference relation yields
\[
        B^2(x^2-4)=x^2(9x^2+37),\qquad x^2-4=(u-u^{-1})^2.
\]
If \(z^2=B^2-97\), take \(v=z(u-u^{-1})\). Then \(v^2=9x^4-60x^2+388\). Set \(X=3x,Y=3v,W=(Y+X^2-30)/2\). Direct expansion gives \(WX^2=W^2+30W-648\). Consequently \(W\ne0\), and \((W,WX)\) lies on \(E:y^2=x^3+30x^2-648x\). This argument does not lose a branch of the quartic or an affine point where a map denominator vanishes.

**Rank and torsion.** For \(E(a,b):y^2=x^3+ax^2+bx\), the dual curve has coefficients \((-2a,a^2-4b)\). Represent an image squareclass by a squarefree signed divisor \(d\mid b\). Apart from the explicitly known classes of infinity and \((0,0)\), a necessary condition is an integral solution
\[
   Z^2=dU^4+aU^2V^2+(b/d)V^4,\qquad \gcd(U,V)=1.
\]
Indeed an odd valuation of the rational x-coordinate outside primes dividing \(b\) is impossible by the equation. Write \(x=d(U/V)^2\) and clear denominators. The square root of an integer, when rational, is integral. The finite checks for the two curves give these obstructions. [Silverman, *The Arithmetic of Elliptic Curves*, Proposition X.4.9](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf) · [Independent integer replay](curve_descent.py)

| Curve | Excluded classes, in order | Moduli, in order |
| --- | --- | --- |
| \(a=30,b=-648\) | \(-1,2,3,-3,6,-6\) | \(64,32,81,64,32,81\) |
| \(a=-60,b=3492\) | \(2,3,6,194,291,582\) | \(16,16,9,16,16,9\) |

The second curve has no negative x-coordinate since \(x^2-60x+3492=(x-30)^2+2592>0\). The two images are exactly \(\{1,-2\}\) and \(\{1,97\}\), represented by infinity and rational 2-torsion. The dual-isogeny index formula gives \(2^{\operatorname{rank}E(\mathbb Q)}=2\cdot2/4=1\). The discriminant is \(16\cdot648^2\cdot3492\); 5 and 7 are good primes. Explicit point counts are 2 and 6. Prime-to-5 torsion injects at 5 and therefore has order at most 2. Its possible 5-primary complement injects at 7, whose group order is prime to 5. Thus \(E(\mathbb Q)=\{O,(0,0)\}\), contradicting \(W\ne0\).

The pinned [Lean module](RationalObstruction.lean) proves the implication directly from the two polynomial identities with arbitrary rational quadratic factors. Its only additional mathematical hypothesis states that every affine rational point of \(E\) has x-coordinate zero. The elliptic-curve group calculation above and the finite modular checks are conventional mathematics. Compiling the module prints its axiom report: propositional extensionality, classical choice and quotient soundness.
