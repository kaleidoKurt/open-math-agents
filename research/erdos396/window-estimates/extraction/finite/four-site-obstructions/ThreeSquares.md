# All rational points on two three-square curves

For either \(d=97\) or \(d=193\), there is no rational number \(B\) for which
\[
              (B-6)^2-73,\qquad (B+6)^2-73,\qquad B^2-d
\]
are all rational squares. The choice of a polynomial substitution plays no part in this statement. Each smooth projective curve obtained by adjoining these three square roots has exactly eight rational points, all above infinity. Each has affine points over every completion of the rationals.

## Selecting two square roots with the same coefficient

The two outside square conditions imply \(B-6,B+6\) have the same sign: otherwise their absolute values sum to 12 and each is at least \(\sqrt{73}>6\). Reflecting \(B\) if necessary, take both positive. Write \(2B=K/h\) in lowest terms, with \(h>0\). For \(i=-6,6\), the numbers
\[
 U_i,V_i=h\bigl(B+i\pm\sqrt{(B+i)^2-73}\bigr)
\]
are positive roots of a monic integer quadratic with sum \(K+2ih\) and product \(73 h^2\), hence integers. Their sum is coprime to \(h\). If a prime divides both, its square divides \(73h^2\), so it divides \(h\) and their sum, a contradiction. The two roots are coprime. The only prime of odd exponent in their product is 73. Consequently one of the two roots is an integer square. This observation works for any positive prime in place of 73.

Choose the square root in each pair in the sense \(U_i=s_i^2\), and set \(R_i=U_i/h\), \(A=-1/(2h)\). Then
\[
 R_i+73/R_i=2(B+i),\qquad -2AR_i=(s_i/h)^2 .
\]
Putting \(v_i=B+i-R_i\) produces the two identities
\[
 ((AT^2+B+i)^2-73)
   =(AT^2+(s_i/h)T+v_i)(AT^2-(s_i/h)T+v_i).
\]
Both rows use the same \(A\). The elliptic obstruction at 97 now shows that \(B^2-97\) is nonsquare. The rank-zero calculation over \(\mathbb Q(\sqrt{-6})\) shows that \(B^2-193\) is nonsquare as well. Reflection preserves the two conclusions. [Obstruction at 97](../four-sites/RankZero.md) · [Obstruction at 193](RankZero193.md)

## Projective points and local affine points

The three monic quadratics in \(B\) have six distinct geometric roots. The two outer root pairs are \(\pm6\pm\sqrt{73}\). None is \(\pm\sqrt d\), since its square is \(109\pm12\sqrt{73}\). Each quadratic contributes distinct simple zeros, so the three squareclasses are independent over \(\overline{\mathbb Q}(B)\). The smooth connected cover of the projective line has degree eight and ramification index two above each of the six roots. At infinity it is unramified. Riemann–Hurwitz gives \(2g-2=-16+6\cdot4=8\), hence \(g=5\). With coordinate \(Z=1/B\), the three square roots after division by \(B\) have respective values \(\pm1\) independently at \(Z=0\). These are eight smooth rational points, and the affine theorem accounts for all other fibers.

For each prime \(p\), take a rational \(B\) with sufficiently negative \(p\)-adic valuation. Every factor \((B+i)^2-d_i\) is then a square in \(\mathbb Q_p\), since \(1-d_i/(B+i)^2\) is sufficiently close to 1. Over the reals take \(B\) positive and sufficiently large. Weak approximation gives a common rational \(B\) passing any prescribed finite collection of these local tests.

## Polynomial substitutions of any positive degree

Let \(P\in\mathbb Q[T]\) be nonconstant. For either triple above it is impossible to have, for all three indices,
\[
    (P(T)+i)^2-d_i=c_i H_i(T)H_i(-T),\qquad
     c_i\in\mathbb Q^\times,\ H_i\in\mathbb Q[T].
\]
The two outside rows are even polynomials. Their difference is \(24P(T)\), so \(P\) is itself even. It has positive even degree. Each \(H_i\) has that same degree, and leading coefficients show that \(c_i\) is a rational square. At \(T=0\) the three identities would make all three numbers in the theorem squares at \(B=P(0)\). [Kernel-checked polynomial implication](ReflectedFactors.lean)
