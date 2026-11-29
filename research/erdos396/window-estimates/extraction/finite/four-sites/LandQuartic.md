# A quartic Land family with favorable carries at both new quadratic factors

Land uses \(N=(m^2-2521)/840\), \(m\equiv391\bmod840\); then \(840(N+i)=m^2-r_i^2\) with \(r_1=41,r_2=29,r_3=1\). For a fourth consecutive position take \(D=-839\) (site \(i=4\)), or \(D=2521\) (site \(i=0\)). The simultaneous balanced factorization uses, for every fixed nonzero integer \(\ell\),
\[
 m=\frac{a^2-4\ell^4-D}{4\ell^2},\quad F_\pm=m+2\ell^2\pm a,\quad
 F_+F_-=m^2-D .
\]
All statements below use growing positive \(a\). This is the same algebraic splitting identity used in the former quartic search at the modulus-24 center. The new feature is the signed-class calculation at all four positions of Land's modulus-840 family. [Land's manuscript](https://github.com/beetree/math_erdos_727/blob/2c0f2bbbbba46f82011a232233bd0c852c197439/erdos_727_partial_proof.tex) · Earlier quartic search at modulus 24.

Take \(\ell=9\). For \(D=-839\) choose \(a=57883+272160t\), and for \(D=2521\) choose \(a=19243+272160t\). Both give \(m\equiv391\bmod840\) identically. We have
\[
 F_+\equiv476,\quad F_-\equiv630\pmod{840}.
\]
For any fixed \(\eta>0\), **every** prime \(p>a^{3/2+\eta}\) dividing either new factor, at every sufficiently large parameter, supplies the carry needed for that site's own governor. Outside a fixed finite set, the prime hits only one of the four sites and only one quadratic factor. The exceptional primes are among divisors of the denominator and nonzero resultants. These large primes cannot divide their quadratic twice.

Indeed for \(q=N+(2521-D)/840=F_+F_-/840\) and \(F_\pm=bp\),
\[
 q/p^2=b^2/840\mp2ab/(840p).
\]
The signed perturbation is \(O(a^3/p^2)=o(1)\), and for \(p\) a unit modulo 840, \(b\equiv F_\pm p^{-1}\pmod{840}\). At the plus factor its square is either 616 or 784 modulo 840, both above 420. At the minus factor its square is exactly 420, and the perturbation is strictly positive. The \(p^2\) digit always gives a carry. The prime has valuation one in \(q\). This proof only needs \(p>C a^{3/2}\) for a sufficiently large absolute \(C\), or any fixed positive exponent margin as stated.

For the six older factors \(F=m+c\), \(c\in\{1,-1,29,-29,41,-41\}\), the analogous formula is \(q/p^2=b^2/840-2cb/(840p)\), so its perturbation is \(O(a^2/p^2)\), small already for \(p>a^{1+\eta}\). At \(m\equiv391\bmod840\) the adverse counts among the 192 units for the level-two digit are \(0,64,0,64,32,0\), respectively. The three adverse signs all fail that digit at \(p\equiv1\bmod840\). Across **all** 32 possible residues \(m^2\equiv1\bmod840\) at least two old signs have an adverse level-two digit at prime residue one. A quadratic-character restriction on \(p\) cannot exclude this class outright: primes \(p\equiv1\) modulo a common multiple of 840 and every nonzero discriminant's conductor split in every one of the finitely many quadratic fields. A compatible splitting prime has polynomial roots mod \(p\); this does not put a root in a progression segment of length \(o(p)\). For the chosen \(\ell=9\), the three old adverse quadratic discriminant squareclasses are represented by \(25729=11\cdot2339,\ 34801=13\cdot2677,\ 12121=17\cdot23\cdot31\), respectively. Each has a prime outside 840 to odd exponent, giving both character values over every old unit class.

Three finite checks illustrate the scope:

* At \(t=4\), \(a=1146523\), \(m=4057144951\) and \(N=19595744230267607\), the complete four-site assertion \(\big(\prod_{i=1}^4(N+i)\big)^2\mid C_N\) holds.
* At \(t=2\), \(a=602203\), \(N=1491427997473263\), the old site \(N+2=2664965\cdot559642621\) has zero carries at the latter prime. Its square exceeds \(a^3\) and \(2(N+2)\).
* At \(t=312\), \(a=84971803\), \(N=591194013595749500225383\), the new plus factor equals \(28\cdot795881264987\). This prime squares above \(a^3\) and its \(p^2\) carry passes at \(N+4\).

The accompanying exact checker verifies the primes by trial division, every prime factor and full required valuation in the successful example, and all unit-class counts. A second pencil, \(D=-839,\ell=3,\ a\equiv4981\bmod30240\), preserves \(m\equiv391\bmod840\) and additionally splits
\[
 m-29=(a-23)(a+23)/36,\qquad m-41=(a-31)(a+31)/36.
\]
The new adverse class counts on its two top factors are 0 and 32. [Exact checker](./land_quartic.py)

## Missing estimate for an all-prime density

The natural parameter interval has length comparable to \(a\); each unsplit factor has size comparable to \(a^2\). Summing the elementary count \(O(1+a/p)\) for its roots is useful well below \(a\). Above \(a\), the endpoint errors already number \(\asymp a^{1+\delta}/\log a\) through \(a^{1+\delta}\), exceeding the entire sample. Ordinary Mertens on residue classes supplies no density of large prime factors of quadratic values on these short parameter progressions. An actual high-prime failure occurs on the first pencil as shown above. Also the median interval \(a<p<a^{3/2}\) for each new factor has a varying perturbation \(a^3/p^2\), so the two favorable top-class counts alone supply no control there. The positive lower bound for Land's original linear-parameter family need not persist along these sparse quadratic values of \(m\).

For calibration, even an idealized first-moment calculation on the \(\ell=9\) pencil with independent lower Kummer digits and the naive reciprocal-prime incidence for each irreducible quadratic gives a total failure allowance exceeding one. At \(p\le a\) this model charges \(8S\), where \(S=\sum_{j\ge4}2^{1-j}\log(1+1/j)\). At \(p>a\) it gives the six old factors \((5/6)((1/2)\log(4/3)+\log(3/2))\). The two new factors cost \(2((1/4)\log(4/3)+(1/2)\log(9/8))\), from the intervals \(1<\log_a p<4/3\) and \(4/3<\log_a p<3/2\). The total is \(1.1023\ldots\), with all larger new-prime costs zero. These weights describe a model and place no unconditional bound on true prevalences. They identify overlap estimates, better local restrictions, or further splitting as substantive missing inputs to an all-four positivity proof. [Original linear-parameter count and signed table](quadratic727.md)

## A subunit comparison on the second pencil and its rigorous linear part

Take \(\ell=3,\ D=-839,\ Q=840\cdot36^2=1088640,\ a\equiv4981\bmod Q\). In each dyadic interval \(X<a\le2X\) let the arithmetic averaging measure be uniform on this progression. Four linear factors \(a-r\) occur, for \(r=23,-23,31,-31\). Their **actual summed mean** of deficient prime incidences is \(<0.119162+o(1)\). The other six irreducible quadratic factors are \(m+1,m-1,m+29,m+41,F_+,F_-\). A rigorous sufficient input for a positive lower dyadic density of full four-site witnesses is that the upper limiting summed mean of their deficient prime incidences is \(<0.880838\), ignoring an arbitrary fixed finite prime set and sending that set upwards. This is a statement on six specified quadratic factors of one parameter. Each large prime hits at most one factor by resultants. For quadratics, repeated prime powers have upper mean \(O(1/P)+o(1)\) beyond \(p>P\): only \(p=O(X)\) can square-divide, each has at most two lifts modulo \(p^2\) outside the fixed discriminants, and \(\pi(CX)=o(X)\). Fixed primes pass the complete valuation demand outside density zero by the polynomial fixed-prime argument cited above.

For \(a=r+bp\) at a linear root, \(q=N+i\) at the corresponding site has the exact expansion
\[
 Qq=\sum_{j=1}^4 A_j(bp)^j,\qquad
 (A_1,A_2,A_3,A_4)=(4r(r^2+515),6r^2+1030,4r,1).
\]
Write \(x=\log p/\log X\), \(h=\lfloor4/x\rfloor\), away from every boundary. The possible carry levels are \(2,\ldots,h\), and \(p\le2X+O(1)\) on a linear factor. For \(2\le j\le4\), all terms with index \(\ge j\) in \(q/p^j\) are constant modulo one in the \(b\)-progression modulo \(Q\). Their numerator mod \(Q\) is
\[
 (p^{-1})^j\sum_{i=j}^4 A_i(4981-r)^i\bmod Q .
\]
When \(x>(j-1)/j\) the remaining terms are \(o(1)\), with sign equal to that of \(A_{j-1}\), the dominating term as \(bp\asymp X\). This resolves integer and half-integer baselines in the same way as at the new quadratics. Thus the first \(t=0,1,2,3\) levels are fixed on \(0<x<1/2,\ 1/2<x<2/3,\ 2/3<x<3/4,\ 3/4<x<1\), respectively.

At fixed \(p\) and its unit class the remaining coordinates are jointly uniform in the \(b\)-progression, uniformly for primes on compact subintervals avoiding the boundaries. Its length \(H\asymp X/(Qp)\) tends to infinity. To verify a nonzero integer Fourier mode, drop the terms already constant modulo one. If some active coordinate has index \(j\ge5\), the smallest such \(j\) gives a quartic leading coefficient of magnitude comparable to \(p^{4-j}\), with the fixed multiplier from the progression step. Its product with \(H^4\) grows as a positive power since \(j x<4\), and the coefficient tends to zero. Otherwise choose the largest active level \(j\le4\); the leading remaining coefficient has degree \(j-1\) and magnitude comparable to \(1/p\), with \(H^{j-1}/p\) growing as a positive power since this level is unfrozen. The elementary linear geometric estimate for degree one and the derivative estimate for degrees two through four give \(o(H)\) in all cases. These claims use only the degrees and nonzero leading coefficients fixed above. Weyl's criterion gives the conditional failure weight \(2^{1+t-h}\) on the unresolved bits. For the removed very small exponents use \(Qq'(r)=A_1\ne0\), Hensel lifting away from a fixed finite set, and the small-prime complete-block estimate of Land. The root-progression endpoint errors sum to \(O(\pi(2X+O(1))/X)=o(1)\). Fixed-modulus Mertens evaluates all remaining bands. [Explicit derivative theorem](https://arxiv.org/abs/2407.02094)

Among the 248832 units modulo \(Q\), the numbers missing each of the first one, first two and first three frozen levels are respectively

| \(r\) | first | first two | first three |
|---:|---:|---:|---:|
| 23 | 129024 | 64512 | 32768 |
| −23 | 165888 | 82944 | 0 |
| 31 | 0 | 0 | 0 |
| −31 | 124416 | 62208 | 29952 |

Let \(f_0=4\) and \(f_t\) be the relevant column sum divided by 248832. Integrating \(f_t2^{1+t-\lfloor4/x\rfloor}\,dx/x\) over those four ranges gives \(0.119160995\ldots\). In addition the deterministic high-prime exclusions for the six quadratics leave old aggregate adverse *unit-class fraction* \(1/2\) for \(x>1\), and new fraction \(1/6\) for \(x>3/2\). In the same comparison model of reciprocal incidences and remaining independent bits their total allowance is
\[
 6S+\tfrac12\big(\tfrac12\log(4/3)+\log(3/2)\big)
 +\tfrac12\log(4/3)+\log(9/8)+\tfrac16\log(4/3).
\]
Combining the modeled quadratic contribution with the rigorous linear-root count gives \(0.990590709\ldots<0.990591\), leaving a margin exceeding \(0.009409\). Replacing the modeled quadratic contribution by the stated **actual** upper bound is the missing estimate. This leaves a positive target after all digit levels, while prime-size constraints alone still do not justify it. [Rational verifier and residue enumeration](./land_quartic_budget.py)
