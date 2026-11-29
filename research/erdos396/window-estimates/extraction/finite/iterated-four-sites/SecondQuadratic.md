# Splitting an even quartic by a second quadratic substitution

Let \(A,B,d\in\mathbb Q\), \(A\ne0\), and suppose \(f(T)=(AT^2+B)^2-d\) is irreducible over \(\mathbb Q\). In particular \(d\) is a nonzero nonsquare. There exist rational \(C\ne0,D\) for which \(f(CU^2+D)\) splits if and only if
\[
                  h\in\mathbb Q^\times,\qquad y^2=(Ah^2+B)^2-d,\quad y\in\mathbb Q.
\]
Given all the affine points with \(h\ne0\), the complete list of substitutions is obtained by putting \(s=Ah^2+B\) and taking
\[
 D=\frac{hs}{y}-\frac{y}{2Ah},\qquad
 C=\frac{h(-s+\epsilon y)}{y}\,u^2,\qquad
 \epsilon\in\{\pm1\},\quad u\in\mathbb Q^\times.                     \tag{1}
\]
Each factorization is into exactly two irreducible quartics, interchanged by \(U\mapsto-U\).

**Proof.** In \(L=\mathbb Q(\sqrt d)\) let \(\alpha=(\sqrt d-B)/A\) and put \(\theta^2=\alpha\). Irreducibility gives \([L(\theta):\mathbb Q]=4\). A root \(w\) of \(CU^2+D-\theta\) generates a field containing \(\theta\). Its degree over \(\mathbb Q\) is eight unless \(w\in L(\theta)\), in which case its degree is four. Both \(w,-w\) then have degree four and are not conjugate since an embedding taking one to the other would fix \(\theta\), which generates their field. This also gives the asserted reflection and rules out every other factorization type.

Write \(w=x+z\theta\) where \(x,z\in L\). Squaring gives \(2Cxz=1\). Then \(t=x/z=2Cx^2\) satisfies
\[
                t+\alpha/t=-2D,\qquad N_{L/\mathbb Q}(t)=h^2
\]
for some \(h\in\mathbb Q^\times\). Subtract the conjugate of the first identity and multiply by \(N(t)\). The result is
\((\alpha-h^2)\bar t=(\bar\alpha-h^2)t\), so \(t=q(\alpha-h^2)\) for \(q\in\mathbb Q^\times\). Taking norms gives \(y^2=s^2-d\) with \(y=Ah/q\). In particular \(y\ne0\). Now \(t=h(\sqrt d-s)/y\) yields the stated \(D\) by substitution.

Conversely this \(t\) has norm \(h^2\). The identity
\[
      (t+\epsilon h)^2=t\bigl(\operatorname{Tr}(t)+2\epsilon h\bigr)
\]
shows that at the representative \(C=\operatorname{Tr}(t)/2+\epsilon h\) one can take \(x=(t+\epsilon h)/(2C)\) and \(z=1/(2Cx)\). This constructs \(w\). The two displayed \(C\)-classes differ by \(d\), since their product is \(h^2d/y^2\). A rational number that is square in \(L\) is a rational square or \(d\) times a rational square. This proves that (1) accounts for every \(C\) compatible with \(t\). Every nonzero Laurent denominator in this proof is justified by \(h\ne0\), \(d\notin\mathbb Q^2\) and \(t\notin\mathbb Q\).

The condition \(h\ne0\) matters. The irreducible polynomial \(f(T)=(T^2+3)^2-8=T^4+6T^2+1\) has \(f(0)=1\). A nonzero \(h\) with \(f(h)\) square would make \((h^2-1)^2,(h^2+1)^2,f(h)\) three rational squares in arithmetic progression with square common difference \((2h)^2\). The case \(h=\pm1\) would give \(f(h)=8\). In every other case Fermat's square-area theorem excludes the progression. For an elementary elliptic check, three such nonzero squares produce a point with \(x>1\) on \(E:y^2=x^3-x\) by taking \(x\) equal to the middle square divided by the common difference. The two-isogeny descent has at most the two squareclasses \(\pm1\) on \(E\) and at most \(1,2\) on its dual \(y^2=x^3+4x\), so the rank is zero. The good reductions at 3 and 5 have orders 4 and 8, giving exactly \(E[2]\). The quartic has no linear factor, and a quadratic splitting into monic factors with opposite linear terms would require the squared linear coefficient to be \(-4\) or \(-8\). Two even quadratic factors are also impossible since \(d=8\) is nonsquare.

## Simultaneous splitting for 97 and 193

Take \(A=73/180,\ B=-7093/180\). Both quartics are irreducible since \(N(\alpha_d)=(7093^2-180^2d)/73^2\) is nonsquare for each \(d\). The two numerators are \(47167849\) and \(44057449\), strictly between consecutive integer squares with respective floors \(6867,6637\). Here a fixed \(D\) gives at most one admissible \(t\) in each quadratic field. Indeed the two alternatives solve \(t^2+2Dt+\alpha_d=0\), and the product of their norms equals the nonsquare \(N(\alpha_d)\).

One can test a given \(D\) without searching for \(h\). For each \(d\), test if \(D^2-\alpha_d\) is a square in \(L_d\). If so, take the two values \(t=-D\pm\sqrt{D^2-\alpha_d}\) and retain one whose norm is a rational square \(h^2\). This gives the two allowed rational squareclasses \(\operatorname{Tr}(t)/2\pm h\). The two quartics split simultaneously precisely when the pairs for 97 and 193 intersect. Their intersection has at most one rational squareclass, since \(97\) and \(193\) generate distinct order-two subgroups of \(\mathbb Q^\times/\mathbb Q^{\times2}\).

For a direct positive example on one row, take \(d=193,\ h=553/73,\ y=1796/219\). Formula (1) gives \(D=-1177191677/72502724\) and coefficient representatives \(40369/1796,\ 960561/131108\). Multiplying the second by \(1/1659^2\) gives \(193/72502724\), recovering the integral orbit. The residual 97 condition on that particular orbit is studied separately. [Fixed-orbit proof and certificates](./Fixed193Orbit.md)

There are only finitely many possible rational centers \(D\). Indeed reflection of the two irreducible quartic factors implies \(f_d(D)\) is a rational square, since the leading coefficient of the degree-eight polynomial is a square. The two equations \(Y_d^2=f_d(D)\) define a smooth projective model of genus five. The four simple finite branch points of each quartic are disjoint from those of the other. Their squareclasses are therefore independent over \(\overline{\mathbb Q}(D)\). On the degree-four cover each of the eight branch points contributes two to Riemann–Hurwitz. Both quartics have even degree, so infinity is unramified. Faltings's theorem now gives the finiteness. Thus even up to the rational change of scale \(U\mapsto uU\), no infinite set of distinct simultaneously splitting substitutions exists. The finite set of rational centers has not been enumerated by this argument. [Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*](https://doi.org/10.1007/BF01388432)

There is a local restriction on integral values of the original parameter \(T\). For \(d=193\), both \(h\) in (1) and a valid center \(D\) have negative \(73\)-adic valuation. For a \(73\)-integral argument, \(180^2 f_{193}\equiv51\bmod73\), a nonsquare. Write \(v_{73}(h)=-r<0\). Then \(v_{73}(s)=1-2r\) and \(y/s\equiv\eta\bmod73\) for \(\eta\in\{\pm1\}\). Formula (1) gives \(D/h\equiv\eta/2\bmod73\). Choose the \(C\)-class with \(\epsilon=-\eta\), so \(C/h\equiv-2\eta\bmod73\) for the displayed representative. Then \(-D/C\equiv1/4\bmod73\) is a local square. The other class differs by \(193\), which is nonsquare modulo 73. Every \(73\)-integral \(T\) gives \(1-T/D\in1+73\mathbb Z_{73}\), a square, hence \((T-D)/C\) has the squareclass of \(-D/C\). Exactly one of the two classes can therefore take even a single \(73\)-integral value of \(T\).

If a simultaneous rational splitting does exist and the old integral classes are reachable, its four sites have a geometric prime-power bound. On integer \(U\) (or any fixed-denominator progression), each of the previously quadratic factors in the old parameter \(T\) becomes quartic, and both quartic residuals in \(T\) split into quartics in \(U\). The product of the four sites is then a constant times a product of pairwise coprime rational polynomials of degree at most four. At primes outside fixed denominators and resultants the entire prime-power demand belongs to a single factor and is \(O(1+|U|^4)\). The same size bound holds at the finitely many remaining primes by Bézout: each pair of cleared integral factors has gcd bounded by a fixed nonzero resultant, so at most one contributes beyond a fixed valuation. Repeated roots within an individual old factor do not affect its degree bound. Pairwise coprimality between groups follows from distinct original roots, and the two factors of each irreducible residual have just been proved distinct. Since each site grows as \(U^{16}\), the bound is of order the fourth root of a site. It does not assert a Kummer carry at the primes in this range. [Four original sites and their factorization](../four-sites/Splitting.md)
