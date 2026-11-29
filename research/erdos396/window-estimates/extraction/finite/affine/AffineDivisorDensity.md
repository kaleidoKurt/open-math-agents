# One affine divisor in finitely many central binomial coefficients

Let \(M(n)=An+B\) with positive integral \(A\). For \(1\le i\le l\), let \(x_i(n)=c_i n+d_i\), with positive integral \(c_i\), and let \(e_i\ge1\) be fixed integers. The intercepts \(B,d_i\) may be any integers. Write \(C(x)=\binom{2x}{x}\). The set
\[
 \{n:M(n)^{e_i}\mid C(x_i(n))\text{ for all }i\}
\]
has a positive natural density. It has the same relative density in every fixed arithmetic progression of \(n\). The finitely many initial inputs with nonpositive divisor or negative binomial index play no role.

## Exact density

Set \(g=\gcd(A,B)>0,\ a=A/g,\ b=B/g,\ y=an+b,\ \Delta_i=ad_i-c_i b\). Thus \(M=gy\), \(\gcd(a,b)=1\), and \(x_i=(c_i y+\Delta_i)/a\). A unit class modulo one is understood to be the single residue zero. For each \(z\in(\mathbb Z/a)^\times\), put \(t_i(z)\in[0,1)\) equal to the least nonnegative residue of \(c_i b z^{-1}\bmod a\), divided by \(a\). Define a bit \(b_i(z)\) by
\[
\begin{array}{c|cccc}
t_i(z)&0&(0,1/2)&1/2&(1/2,1)\\ \hline
b_i(z)&[\Delta_i<0]&0&[\Delta_i\ge0]&1 .
\end{array}
\tag{1}
\]
Choose \(Z\) uniformly from these unit classes and \(U_1,\ldots,U_s\) independently uniformly on \((0,1)\), independently of \(Z\). Write
\[
 F_s=\Pr\left[
 b_i(Z)+\sum_{j=1}^s {\bf1}_{\{c_i U_j\}\ge1/2}\ge e_i
 \quad\text{for every }i\right].
\]
Braces in the indicator denote fractional part. The same \(Z,U_1,\ldots,U_s\) are used for every row. Let \(Y_j\) be the parts of the uniform stick-breaking process as in Ford–Konyagin's Theorem 1. Then the exact density is
\[
       \mathbb E\prod_{j\ge1} F_{\lfloor1/Y_j\rfloor-1}.
\tag{2}
\]
The formula also covers repeated or proportional rows. [Ford–Konyagin, Theorem 1 and Lemma 3.3](https://arxiv.org/pdf/1909.03903)

## Proof

1. **Local carries.** Work with \(X<y\le2X,\ y\equiv b\bmod a\). For each sufficiently large simple prime \(q\mid y\), write \(q\equiv z\bmod a\). At level \(q\) the fraction \(x_i/q\) equals \(c_i(y/q)/a+\Delta_i/(aq)\), and \(y/q\equiv b z^{-1}\bmod a\). Thus (1) is the exact eventual unit-level carry. At level \(q^j,\ j\ge2\), the carry indicator is
\[
 {\bf1}_{\{c_i T_j+\Delta_i/(aq^j)\}\ge1/2},
 \qquad T_j=\{y/(aq^j)\}.
\]
For \(q>X^\epsilon\) the perturbation tends to zero uniformly. Fixed neighborhoods of the finitely many discontinuities of the functions \(u\mapsto{\bf1}_{\{c_i u\}\ge1/2}\) have arbitrarily small limiting torus measure by step 3. This includes the jumps at integer arguments.

2. **Small-prime demand.** At a fixed prime \(p\), \(v_p(An+B)\) has a tail tending to zero: for exponents above \(v_p(A)\) the congruence is either empty or has density \(p^{v_p(A)-E}\) at depth \(E\). After truncating this valuation, sufficiency follows from \(\kappa_p(c_i n+d_i)\to\infty\) in probability, where \(\kappa_p=v_p(C)\). Indeed, above the fixed terminal \(v_p(c_i)\) digits the other digits are uniform in every fixed-length block as \(n\) varies, and every digit \(>(p-1)/2\) forces a carry. This handles all primes dividing any fixed coefficient, including \(g\) and \(a\).

   All \(p>B_0\) with \(p^2\mid y\) cost \(O_a(X/B_0)\) before normalizing by \(X/a\); choose \(B_0\) above the exceptional fixed primes. For a simple remaining \(p\), the parameter \(n\) runs through one class \(n_0+pt\). After dropping the units digit, \(x_i(n)\) has upper quotient \(\lfloor x_i(n_0)/p\rfloor+c_i t\), of unit slope modulo \(p\). On \(X^{1/(h+1)}<p\le X^{1/h}\), failure requires at most \(e_i-1\) large digits among the lowest \(h-1\) of that quotient. Completing to periods \(p^{h-1}\le X/p\) bounds the count by
\[
 O\left(\frac Xp(1+h)^{k-1}(2/3)^{h-1}\right), \qquad k=\max_i e_i .
\]
The implicit constant may depend on the fixed data. The reciprocal-prime mass of every band is bounded absolutely. Sum for \(p\le X^\epsilon\), union over the finite rows, and send \(B_0\to\infty\). The limiting small-prime loss is \(O(e^{-\gamma/\epsilon})\) for some \(\gamma>0\) and sufficiently small \(\epsilon\).

3. **Marked factorial moments.** Expand the indicator of no bad prime \(q>X^\epsilon\) by finite inclusion–exclusion over ordered distinct tuple primes divided by \(t!\), with \(t\le1+1/\epsilon\). Discard repeated prime factors at cost \(o_\epsilon(X)\) even after the bounded tuple multiplicity. Put \(v_h=\log q_h/\log X\). Trim the slabs \(|\sum v_h-1|\le\eta\) and \(|jv_h-1|\le\eta\) for \(j\le2+\lceil1/\epsilon\rceil\). The loss is \(O_\epsilon(\eta)+o(1)\), by bounding multiples of \(D=\prod q_h\) by \(2X/D\), then applying Mertens in the fixed prime classes. The resulting active powers at \(q_h\) are \(j=2,\ldots,\lfloor1/v_h\rfloor\); all satisfy \(q_h^j\le X^{1-\eta}\), and the next power exceeds \(X^{1+\eta}>2\max_i x_i\) for large \(X\).

   Fix all classes \(q_h\equiv z_h\bmod a\). The unmarked normalized tuple measure on the simplex \(\sum v_h<1,\ v_h>\epsilon\) is \(\varphi(a)^{-t}\prod_h dv_h/v_h\), after removing the slabs. Indeed for \(D\le X^{1-\eta}\) the count of eligible multiples is \(X/(aD)+O(1)\); the sum of the errors is \(O_t(X^{1-\eta})\). Mertens in progressions gives the product measure.

   The active phases \(y/(a q_h^j)\bmod1\) are jointly uniform against this measure. For a nonzero fixed Fourier vector choose an active prime \(q_h=v\) and fix the cofactor \(r=y/D\) and all other primes. Its residue class is fixed by \(r\prod z_i\equiv b\bmod a\). In a dyadic box \(N_i<q_i\le2N_i\), the phase in \(v\) is a linear term plus \(\sum_{\ell\ge1}\beta_\ell/v^\ell\) with \(\beta_\ell=k_{h,\ell+1}(r/a)\prod_{i\ne h}q_i\). Enforcing \(v\equiv z_h\bmod a\) by additive characters only changes the unrestricted linear coefficient. At the smallest active \(\ell_0\), \(|\beta_{\ell_0}|/N_h^{\ell_0}\gg_a X^\eta\) on each nonempty section, all coefficient ratios are bounded in terms of the fixed vector, and \(|\beta_{\ell_0}|\ll X\). Take the parameter in Ford–Konyagin Lemma 3.3 to be \(X^{\min(\epsilon/20,\eta/2)}\le N_h^{1/6}\). All hypotheses hold with bounded derivative order. Each section is an interval up to finitely many cuts. The prime sum is \(O(N_h X^{-\xi})\) for some fixed \(\xi>0\). Since \(\prod N_i\le2X/r\), summing other primes, \(O_\epsilon(\log^t X)\) boxes and \(1/r\) gives \(o(X)\). Fixed trigonometric approximations give the desired torus law. Take \(X\to\infty\) before shrinking boundary neighborhoods and slabs.

   Consequently the \(t\)-tuple integrand for bad primes is \(\prod_h(1-F_{\lfloor1/v_h\rfloor-1})\). The simplex measure \(\prod_h dv_h/v_h\) is the ordered factorial moment measure of the stick-breaking parts. Its first-stick proof, and the finite inclusion–exclusion and dyadic summation, are given in the half-index derivation. Take \(\epsilon\downarrow0\) using step 2 and bounded convergence. This proves (2). For \(n\equiv n_0\bmod D_0\) use \(y\equiv an_0+b\bmod aD_0\), and classify tuple primes modulo \(aD_0\). The unmarked count is \(X/(aD_0 D)+O(1)\), whether or not the prescribed residue is a unit modulo \(D_0\); the cofactor class is still fixed. Uniform units modulo \(aD_0\) project to uniform units modulo \(a\). Fixed primes dividing \(D_0\) are harmless by the same fixed-prime argument applied to the progression. This gives the identical limit. [Half-index factorial-moment derivation](../coherent/HalfIndexDensity.md)

4. **Positivity and the density-one cases.** The interval \(1-1/(2\max_i c_i)<u<1\) has length \(\tau>0\), and every row receives a carry there. Therefore \(F_s\ge \Pr(\mathrm{Bin}(s,\tau)\ge k)\). For some \(v_0\in(0,1/2)\), this exponential tail gives \(1-F_{\lfloor1/v\rfloor-1}\le v\) for every \(0<v\le v_0\). With positive probability all stick parts are at most \(v_0\): require the first \(N\) independent uniform fractions to lie in \((v_0/4,v_0/2)\), with \((1-v_0/4)^N<v_0\). On that event the product in (2) is at least \(\exp(-2\sum_jY_j)\ge e^{-2}\). Density one holds exactly when all \(e_i=1\) and every \(b_i(z)=1\) for every unit class. Otherwise \(F_0<1\); on the event that some part exceeds \(1/2\), of probability \(\log2\) by the one-point factorial measure, the product is at most \(F_0\).

## Three possibilities for one row

For one row \(x=cn+d\) and power \(e\), let \(h=a/\gcd(a,c)\), \(\Delta=ad-cb\), and let \(c_e\) be Ford–Konyagin's density for \(u^e\mid C(u)\), with \(c_0=1\).

| Reduced slope denominator | Bottom-level law | Natural density |
| --- | --- | --- |
| \(h=1\) | \([\Delta<0]\) | \(c_{e-[\Delta<0]}\) |
| \(h=2\) | \([\Delta\ge0]\) | \(c_{e-[\Delta\ge0]}\) |
| \(h\ge3\) | One independent fair bit | \(\displaystyle \mathbb E\prod_j\Pr(\mathrm{Bin}(\lfloor1/Y_j\rfloor,1/2)\ge e)\) |

In the third case the residues \(t(z)\) avoid both \(0\) and \(1/2\), and \(z\mapsto-z\) pairs complements. In the second case \(\Delta=0\) cannot occur, since \(\gcd(a,b)=1\) would imply \(a\mid c\). Each higher-level bit for a single row is fair since multiplying a uniform circle coordinate by \(c\ge1\) preserves measure.

For \(e=1,h\ge3\), including \(3n+1\mid C(n)\), the common density is between \(147753387795727/2^{48}\) and \(147760950597249/2^{48}\), approximately 0.525. The integer verifier applies the renewal relation \(xF(x)=\int_0^x f(t)F(x-t)\,dt\) with \(f(t)=1-2^{-\lfloor1/t\rfloor}\), rounding the monotone endpoint bounds outward at grid \(2^{16}\). For \(0<t\le1/M\), \((1-f(t))/t\le(M+1)2^{-M}\); this justifies \(2^{48}-1\) as the lower bound on the first cell's scaled value. [Integer computation](./affine_constant.py) · [Underlying monotone recurrence](../coherent/fk_density.md)

## Check of the shorter direct positive-density construction

Let \(t=k+2\). Choose \(t\) distinct positive log exponents summing to one, all sufficiently close to \(1/t\) and strictly below \(1/(k+1)\). Take disjoint small intervals around them; the first \(t-1\) are narrow enough that the last includes a neighborhood of all complementary exponents. Restrict each prime to \(1\bmod a\), and the product to \((X^{1-\delta},X^{1-\delta/2}]\). Mertens in progressions gives the last prime harmonic mass \(\gg_a\delta\) uniformly over the other primes, whose individual masses are fixed positive numbers. The cofactor is \(r\equiv b\bmod a\), with \((1+o_\delta(1))X/(aD)\) choices per product. It is smaller than every tagged prime, so each label is unique and each tagged valuation is one.

Put every phase at powers \(2,\ldots,k+1\) in \((1-1/(4\max_i c_i),1-1/(8\max_i c_i))\). Every scaled row phase lies in \((3/4,1-1/(8\max_i c_i))\), apart from immaterial endpoints; for large \(X\) the perturbations from \(\Delta_i\) preserve all carries. The reciprocal-phase proof above gives this joint constraint a fixed positive factor, and all power margins are fixed independently of \(\delta\). Every row receives \(k\) carries at each tagged prime. All residual primes divide \(r\le2X^\delta\), so their unconditional loss is \(O(e^{-\gamma/(2\delta)})\), smaller than the marked main term \(\gg\delta\) for sufficiently small fixed \(\delta\).

The 2021 MathOverflow discussion records the arbitrary-affine-divisor infinitude heuristic from user Random and the Ford–Konyagin suggestion from Ofir Gorodetsky. The published Ford–Konyagin theorem supplies the constants \(c_e\) for the original index. The argument here uses one moving divisor shared by all rows. Consecutive unrelated moving divisors remain outside its scope. [Primary discussion](https://mathoverflow.net/questions/401222/can-2n-choose-n-ever-be-divisble-by-2n1-for-positive-integer-n)


## Related results and independent calculation

Pomerance treated individual shifts of slope one and proved that every fixed forward shift divides the central binomial coefficient for almost every index. His later result covers the first-power forward product up to a logarithmically growing width. Ford and Konyagin proved the original positive density for powers of the unshifted index. The shared-divisor formula above extends the marked-prime argument to distinct affine indices and fixed arithmetic progressions. [Pomerance, 2015](https://www.math.dartmouth.edu/~carlp/catalan5.pdf) · [Pomerance, 2026](https://math.dartmouth.edu/~carlp/binomint.pdf) · [Ford and Konyagin](https://arxiv.org/abs/1909.03903)

This research is credited to @kaleidoKurt. The companion proof uses a second equidistribution argument and gives an independent integer enclosure for the generic density. As a consequence, the two coprime factors 3n+1 and 3n+2 divide the same central binomial coefficient together on a set of lower density greater than 0.04985. [Companion proof and numerical verifier](SharedDivisor.md)
