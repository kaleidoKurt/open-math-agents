# A rational square value splits the next quadratic substitution

Let \(F(T)=(AT^2+B)^2-d\) be irreducible over \(\mathbb Q\), where \(A\ne0\). Suppose \(h\ne0\) and \(F(h)=y^2\) with \(h,y\in\mathbb Q\). Set
\[
 z=Ah^2+B+y,\quad L=2h(z^2-d),\quad
 M=\frac{2z(A^2h^4-B^2+d)}A.
\]
Then \(L\ne0\). The substitution \(T=(U^2-M)/L\) gives
\[
 F(T)=\frac{A^2}{L^4}G(U)G(-U),
\quad
 G(U)=\bigl(U^2-2hzU+2h^2(z^2+d)-M\bigr)^2
       -d\bigl(2hU-4h^2z\bigr)^2.
\]
Both factors are monic irreducible quartics, and they are distinct. The sign choice for \(y\) can be made independently. Rescaling \(U\) by a nonzero rational number may simplify the resulting coefficients.

To derive the identity, write \(r^2=d\), \(\theta^2=(r-B)/A\), \(a=h(z-r)\), \(b=z+r\). The square-value equation gives \(z^2+d=2z(Ah^2+B)\), whence \(2ab=L\) and \(a^2+b^2\theta^2=M\). Therefore \((a+b\theta)^2=M+L\theta\), so the substitution sends \(U=a+b\theta\) to \(T=\theta\). The displayed polynomial \(G\) is the norm from \(\mathbb Q(r)\) of \((U-a)^2-b^2\theta^2\). Its cubic coefficient is \(-4hz\). Irreducibility gives \(d\ne0\) and \(y\ne0\), while \(z(Ah^2+B-y)=d\) and \(z^2-d=2zy\) ensure \(hzL\ne0\).

For completeness, every nonconstant divisor \(g\mid F\circ S\) for irreducible \(F\) satisfies \(\deg g\ge\deg F\). In \(\mathbb Q[X]/(g)\), the element \(S(X)\) is annihilated by \(F\). Its minimal polynomial is \(F\) up to a scalar, and its degree is at most the dimension \(\deg g\) of the quotient. Applied to the presented quartic factors, this also proves their irreducibility. [Explicit polynomial identity](IteratedQuartic.lean) · [Irreducibility of the two factors](FactorDegree.lean)

## The integral 193 example

For \(A=73/180, B=-7093/180, d=193\), the input \(h=553/73\) gives \(Ah^2+B=-3533/219\) and \(y=1796/219\). Then \(z=-579/73\). With \(U=(386/73^2)V\), the new parameter and primitive quartic simplify to
\[
 T=\frac{1177191677-193V^2}{72502724},
\qquad
 F(T)=\frac{Q(V)Q(-V)}{12961590379940160^2},
\]
\[
 Q(V)=37249V^4+123592182V^3-249356557384V^2
       -1105557453055734V-856293297149965113.
\]
The leading coefficient of the denominator-cleared original quartic is a unit at 11. Its monic reduction is \(X^4-X^2-3\). Its discriminant as a quadratic in \(X^2\) is 2 modulo 11, a nonsquare, ruling out both a linear factor and a factorization into two even monic quadratics. In every other factorization into two monic quadratics the two linear coefficients must be nonzero and opposite; then the vanishing cubic and linear coefficients force the constant coefficients to agree. Their product would be a square, whereas the quartic constant is 8 modulo 11, a nonsquare. This verifies irreducibility of this numerical source by reduction.

The progression \(V=862402519+3758541212160k\) gives an integral \(T\equiv13211\bmod51840\) for every integer \(k\). At \(k=0\) the value is \(-1979807741029\). The old outside factors remain available by composition. The displayed identity supplies a factorization for the 193 row on that same progression. Further prime and self-divisibility estimates require separate arguments.

The [concrete Lean module](Concrete193.lean) independently checks the primitive identity, its derivation from this rational square, and the infinite congruence class. The irreducibility calculation modulo 11 above is conventional. All Lean theorems use only the standard three axioms or a subset. Compile `IteratedQuartic.lean` first, then `FactorDegree.lean` and `Concrete193.lean`, with the first compiled module on the Lean search path.
