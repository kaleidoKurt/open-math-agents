# Three simultaneous rational quadratic factorizations at discriminants 73, 193, 73

Suppose that the polynomials
\[
     (AT^2+B+i)^2-d_i,\qquad i=-6,0,6,\quad (d_{-6},d_0,d_6)=(73,193,73)
\]
all split into rational quadratics, with rational \(A\ne0\). Then \(31,870,410\) divides the reduced denominator of \(2B\). An exhaustive integer calculation strengthens the numerical lower bound on this denominator to \(10^{13}+1\). A genus-two quotient implies that there are only finitely many possible \(B\), although their determination remains open here.

## An exact integer criterion

Replacing \((A,B)\) by \((-A,-B)\) exchanges the outside quartics. We may assume \(B>0\). Indeed, comparison of factor coefficients gives \((B+i)^2\ge d_i\), so \(B^2\ge193\) and all three centers have the same sign. Write \(2B=K/h\) in lowest terms, with \(K,h>0\). A simultaneous split for some rational \(A\ne0\) is equivalent to three factorizations \(s_i t_i=h\) into positive coprime factors satisfying
\[
 K=s_0^2+193t_0^2,\qquad K+12h=s_6^2+73t_6^2,\qquad K-12h=s_{-6}^2+73t_{-6}^2.
\]

To verify the forward direction, normalize the quadratic factors to leading coefficient \(A\). As in the [common-split coefficient argument](CurveAudit.md), the equations for each factorization are equivalent to a choice of \(R_i\) with
\[
  R_i+d_i/R_i=2(B+i),\qquad -2A R_i\in(\mathbb Q^\times)^2.
\]
Both roots are positive. The numbers \(U_i=hR_i\) and \(V_i=hd_i/R_i\) have integral sum \(K+2ih\) and product \(d_i h^2\). They solve a monic integral quadratic, so both are integers. All three \(U_i\) belong to the same rational squareclass. For each prime \(p\), choose an index with \(p\nmid d_i\), possible because \(73,193\) are coprime. If \(p\nmid h\) both roots are units. If \(p\mid h\), their sum is a unit and the total valuation is \(2v_p(h)\). In both cases \(v_p(U_i)\) is even, and the common squareclass makes every \(U_i\) a square. Put \(U_i=s_i^2\). Since \(s_i^2\mid d_i h^2\) and \(d_i\) is squarefree, \(s_i\mid h\). Then \(t_i=h/s_i\) and \(V_i=d_it_i^2\). Coprimality of \(K,h\) implies \(\gcd(s_i,t_i)=1\).

Conversely, given the three integer factorizations, take \(A=-1/(2h)\) and \(R_i=s_i^2/h\). The first equation follows from their sums, and \(-2AR_i=(s_i/h)^2\). This accounts for both possible choices of conjugate root in every row. In particular, a square \(B^2-193\) without compatible quadratic coefficients need not meet this integer criterion.

## Small primes forcing denominator support

Modulo any \(m\) coprime to \(h\), a row \(k=s^2+d t^2\) with \(st=h\) requires a unit \(s\) with \(s^4+d h^2\equiv k s^2\pmod m\). Testing the three rows at once excludes every unit \(h\) at all eight moduli
\[
  8,9,5,11,13,17,19,23.
\]
Thus each of \(2,3,5,11,13,17,19,23\) divides \(h\). For example, if \(h\) is odd then all rows are 2 modulo 8, though their differences are 4 modulo 8. When \(5\nmid h\), the allowed residues have form \(u+3h^2/u\), with only two possible nonzero squares \(u\). The three required residues are distinct. The other cases are included in the [portable finite Lean proof](Denominator193.lean) and the [independent integer verifier](split193.cpp).

Four further tests give restrictions on the Legendre symbol of \(h\) for primes not dividing it. The required signs at \(41,89,97,137\) are \(+,-,+,+\) respectively. The integer verifier directly enumerates both factors modulo each prime to establish these exclusions.

## Exhaustive denominator bound

For each multiple \(h\le10^{13}\) of the forced product, apply the four additional character tests. Factor \(h\) and enumerate all positive unitary divisors by assigning each exact prime power to one of the two factors. Form the sorted list \(s^2+73(h/s)^2\). For each potential center \(K=s^2+193(h/s)^2\), check membership of both \(K-12h\) and \(K+12h\). This tests all numerators and allows extra nonreduced centers, which is harmless for exclusion. Signed 128-bit arithmetic accommodates every value, including \(193\cdot10^{26}+10^{26}\). The run counted 313,770 multiples, 20,672 denominators passing the four character tests, 15,560,192 candidate center factorizations and zero matches. Replay with `clang++ -O3 -std=c++17 split193.cpp -o split193 && ./split193`.

## Finiteness and the limit of the local method

From the [two outside splits](CurveAudit.md), \(x=u+u^{-1}\) is rational with \(x\ne0\), \(x^2-4=(u-u^{-1})^2\ne0\), and \(B^2(x^2-4)=x^2(9x^2+37)\). Set \(t=x^2\). The three numbers \(t,t-4,9t+37\) are rational squares, the last because it equals \((B(u-u^{-1})/x)^2\). If \(B^2-193\) is a rational square, then so is
\[
 f(t)=(t-4)(B^2-193)=9t^2-156t+772.
\]
Thus \(t\) yields a rational point on \(Y^2=t(t-4)(9t+37)f(t)\). The quintic has five distinct roots, since the three linear factors have distinct roots and \(f\) has negative discriminant \(-3456\). The smooth projective curve has genus two. Faltings's theorem gives finitely many \(t\), hence finitely many \(B\) since \(t\ne4\). This argument also bounds the number of centers satisfying just the third square condition. [Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*](https://doi.org/10.1007/BF01388432)

The full system has a common local solution at any prescribed finite set of primes, even if real solvability is imposed as well. Choose a positive rational \(h\) with \(v_p(h)\ge3\) for each prescribed prime and small enough in the real absolute value. This is possible by using a sufficiently large denominator prime to their product. Set \(B=1/(2h), A=-1/(2h)\). For each index solve
\[
 F_i(s)=s^4-(1+2ih)s^2+d_i h^2=0.
\]
At 1, \(F_i(1)=-2ih+d_i h^2\) has valuation at least 3, whereas \(F_i'(1)=2-4ih\) is a unit at odd primes and has valuation 1 at 2. Hensel's inequality gives a unit root at all prescribed primes. For positive real \(h\) sufficiently close to zero the simple real root at 1 persists. The roots produce \(R_i=s_i^2/h\) at every selected place. Here \(h\) is a local construction parameter and need not be the reduced denominator used in the global criterion. Thus the mandatory denominator primes give genuine obstructions to integral charts with unit denominator, while finite-place solubility cannot by itself exclude a rational split.
