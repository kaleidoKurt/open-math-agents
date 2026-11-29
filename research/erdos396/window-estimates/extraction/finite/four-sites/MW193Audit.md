# Independent check of the Mordell–Weil restriction at 193

John Cremona's generator table gives \(P=(-3,15)\) and \(T=(0,0)\) as generators of the infinite and order-two factors of \(E:Y^2=X^3+55X^2+81X\). Its displayed model is obtained by adding 18 to \(X\). A finite common split gives \((X,Y)=(9u^2,9uw)\), where \(u\ne0,\pm1\) and \(w^2=9u^4+55u^2+9\). In the usual rational 2-isogeny descent map the point has squareclass 1; the classes of \(P,T\) are respectively \(-3,81\). Hence the point has the form \(nQ+\tau\) for \(Q=2P\), \(\tau\in\{O,T\}\), and \(n\ne0\). This last exclusion follows because the two torsion points have nonfinite or zero first coordinate. [Cremona's exact row](https://github.com/JohnCremona/ecdata/blob/master/allgens/allgens.60000-69999#L31306)

Up to sign the splitting center is \(B=(X+9)Y/[X(X-9)]\). Replacing \((X,Y)\) by \((81/X,-81Y/X^2)\) adds \(T\) and fixes this expression exactly. Changing the sign of \(B\) preserves the local tests by negating all three roots and interchanging the two outside discriminants. At a good prime \(p\notin\{2,3,37,73,193\}\), the classes at infinity or with \(X\in\{0,9\}\) may be retained without testing. At any other class \(B\) is integral locally. A splitting root \(R_i\) satisfies the monic polynomial \(R_i^2-2(B+i)R_i+d_i\), whose unit constant term makes both roots units. Their common rational squareclass therefore reduces to a common squareclass in the residue field.

The [independent verifier](mw193_audit.py) computed the orbit of \(Q=(144/25,6228/125)\) in short Weierstrass coordinates \(z=X+55/3\). It used discriminant square roots to test all three local squareclasses, and the sign-invariant \(B^2\) to test each orbit element. For the 22 primes listed in the file it reproduced every order and every enlarged divisor. For a previous forced divisor \(D\) and a prime with order \(m\), retain orbit indices divisible by \(\gcd(D,m)\) and take their gcd with \(m\). This integer divides every eligible \(n\). Taking its lcm with \(D\) gives the next forced divisor. The result is \(N=2165174569958400\mid n\).

## Height constants

Write \(H([s:t])=\max(|s|,|t|)\) for primitive integer coordinates and \(h=\log_{10}H\). The two degree-four morphisms used are
\[
 [(X^2-81Z^2)^2:4XZ(X^2+55XZ+81Z^2)],\qquad
 [(X+9Z)^2(X^2+55XZ+81Z^2):XZ(X-9Z)^2].
\]
The first gives the duplication map in the first coordinate, and the second gives \(B^2\). Neither pair has a common projective root. For the quadratic \(g(X)=X^2+55X+81\), one has \(g(9)=657\), \(g(-9)=-333\), \(g(0)=81\). Each coefficient in the two pairs has magnitude at most \(10^4\), giving a pointwise upper bound \(H'\le10^5 H^4\).

For the lower bound let \(D\ne0\) be the resultant of either pair \(F,G\). The adjugate of the degree-seven Sylvester multiplication matrix gives identities expressing \(DX^7\) and \(DZ^7\) as linear combinations of \(F,G\) with cubic coefficients. Every coefficient of these cubics has magnitude at most \(7!10^{28}\) by the determinant expansion. At a primitive input \((s,t)\), the common divisor of the two output integers divides \(D\), since it divides both \(Ds^7\) and \(Dt^7\). Evaluating the identity for the larger input coordinate and dividing out this common divisor gives \(H^4\le8\cdot7!10^{28} H'<10^{33}H'\). This accounts for rational cancellation in the output.

Write \(\lambda(R)=\lim_{k\to\infty}4^{-k} h(X(2^kR))\). Telescoping the duplication inequalities gives \(h(X(R))-11\le\lambda(R)\le h(X(R))+5/3\). In this normalization \(\lambda\) is a positive scalar multiple of the canonical Néron–Tate height, so \(\lambda(nQ+\tau)=n^2\lambda(Q)\). Exact repeated rational duplication from \(P\) gives \(H(X(8Q))>10^{122}\), hence \(\lambda(Q)>111/64\).

Let \(h_0=\operatorname{den}(2B)\), with numerator of magnitude \(K\). The [integer representation](Split193.md) gives \(K=s^2+193t^2\le194h_0^2\) for \(st=h_0\). Therefore \(h(B^2)\le4\log_{10}h_0+5\). The lower height bound for the second morphism then yields
\[
 \log_{10}h_0\ge \lambda(nQ+\tau)-67/6
   > (111/64)N^2-67/6
   > 8\cdot10^{30}.
\]
Thus the claimed \(10^{10^{30}}\) denominator threshold follows with room to spare. The finite sieve and height computation yield no absolute upper bound on a hypothetical rational solution.
