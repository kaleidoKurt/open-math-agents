# Growing factorial windows to the right of a Pell endpoint

Let \(\alpha=5+\sqrt{24}\), \(\alpha^r=U_r+V_r\sqrt{24}\), and \(n_r=2+49V_{2r}^2\). Take \(n_r\) as the **left** endpoint in the factorial-square question. Put \(B=\log r\), write \(\log_j\) for the \(j\)-fold iterated natural logarithm where positive, and put
\[
 \delta=1-\frac{1+\log\log2}{\log2},\qquad
 Y(B)=B^2\log B\,(\log_2 B)^\delta\log_3 B .
\]

**Fixed width.** For each fixed \(d\ge1\), a density-one set of positive indices satisfies, at every prime \(p\le Y(B)\), both
\[
 2v_p((n_r+d)!)\le v_p((2n_r)!),\qquad
 v_p\!\left(\prod_{i=1}^d(n_r+i)\right)\le v_p\binom{2(n_r+d)}{n_r+d}.
\]
For the earlier window ending at \(n_r\), its positive lower-density bound remains valid through the larger cutoff \(Y(B)\); the lower bound is \(e^{-\gamma_E}/2\) at widths 3 through 51. For that earlier window there is also **density one** at every fixed width for any cutoff \((\log r)^{1+o(1)}\).

**Growing width.** For each \(0<\lambda<1/(4\log2)\), take \(d=\lfloor\lambda\log r\rfloor\). A density-one set of indices satisfies both displayed tests at every prime \(p\le c B^2/(1+\log(d+2))\) for sufficiently small fixed \(c>0\). For the ordinary descending test alone, this holds for every \(0<\lambda<1/(2\log2)\). Each density-one assertion also holds relatively on every fixed positive-step progression of indices. The remaining prime factors can grow exponentially in \(r\), and controlling them is still needed to settle the original problems. [Earlier downward-window bounds and conventions](QuadraticCutoff.md) · [Exact #727 statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/727.lean)

## All rows to the right are independent

For a row \(n_r+i\), \(i\ge1\), take \(\beta+\beta^{-1}=s_i=(-96i-94)/49<-2\). The row's trace at an occupied prime is
\[
 \alpha^{4r}+\alpha^{-4r}=(96 n_r-94)/49\equiv s_i
       \pmod{p^{v_p(n_r+i)}}\qquad(p>7).
\]
The two algebraic numbers \(\alpha,\beta\) are multiplicatively independent. Indeed if nonzero powers were equal, \(\beta\) would be an algebraic unit, since both it and its inverse would satisfy monic equations over algebraic integers. Both roots are real and neither has absolute value one, so neither is a root of unity. A nonzero power of \(\alpha\) is irrational, so \(\mathbb Q(\beta)=\mathbb Q(\sqrt6)\). The norm of \(\beta\) is one, and it is negative at both embeddings. The positive norm-one units of \(\mathbb Z[\sqrt6]\) are the powers of \(5+2\sqrt6\): it is the least such unit exceeding one, by \(x^2-6y^2=1\), and division by a power gives the assertion. Thus \(s_i=-2U_j\) for some \(j\ge0\).

But \(U_{j+2}=49U_j+240V_j\), so \(U_j\equiv1\) or 5 modulo 48. The proposed equality \(96i+94=98U_j\) would require \(U_j\equiv47\bmod48\). The contradiction holds for every positive \(i\), with no upper bound. [Lean verification on the actual Pell coordinates](lean/RisingTrace.lean)

## Independent rows at growing primes

Work on \(R/2<r\le R\) and put \(B=\log R\) in this proof. Let \(z=z(p)\) be the least positive \(j\) with \(p\mid V_j\), and \(b_p=v_p(V_z)\). The norm-one group gives \(z\mid p-\chi_p\), \(\chi_p=(24/p)\), for \(p>3\). Let \(e=v_p(n_r+i)>0\) and \(D=1+\log(d+2)\). The short trace relation in the quadratic-cutoff proof applies unchanged to the negative shift \(-i\):
\[
 \min(e,b_p)\log p\ll \sqrt{zD}+D. \tag{1}
\]
For clarity, among the \(>2z\) integers \(u+4rv\bmod2z\) with \(0\le u\le\lceil\sqrt{2zD}\rceil,\ 0\le v\le\lceil\sqrt{2z/D}\rceil\), two coincide. Use their difference in \(49^{|v|}(S_{|u|}(10)-S_{|v|}(s_i))\), where \(S_j(t+t^{-1})=t^j+t^{-j}\). Independence makes this a nonzero integer. The two trace congruences make it divisible by \(p^{\min(e,b_p)}\). Its logarithmic height is \(O(|u|+D|v|+1)\), proving (1). [Complete trace argument, including the split local algebra](QuadraticCutoff.md)

For \(p>24d+7\) an occupied row is unique and \(p\nmid V_{4r}\). Indeed a singular class would give \(n_r\equiv2\) or \(24n_r\equiv-1\bmod p\), forcing \(p\mid i+2\) or \(p\mid24i-1\). On every occupied residue class of indices modulo \(z\), the digits of \(n_r\), and of any fixed translate, starting at position \(b_p\) permute in blocks of length \(p^h\). This follows from the exact \(p\)-adic distance law. Choose \(h=\lfloor B/(4\log p)\rfloor\). A demand \(e\log p\le B/10000\) is covered by those digits except on \(O(R\exp(-c_1 h)+zp^h)\) indices per prime. If \(b_p\log p\le B/512\), the same bound holds after discarding extremely high row valuations: for each occupied row the congruence modulo \(p^{b_p+\lfloor h/32\rfloor}\) occupies at most one residue modulo \(p^{\lfloor h/32\rfloor}\) in a regular index class. The resulting additional error is \(O(dR p^{-\lfloor h/32\rfloor}+dz)\). All these estimates apply to the ordinary test at right endpoint \(n_r+d\); at \(p>2d\) it is exactly equivalent to the square test at left endpoint \(n_r\). The errors can be summed over any fixed power of \(B\), even after multiplying by \(O(d)\) for \(d=O(B)\). [Digit permutation](lean/SquareDigits.lean) · [Carry bounds and the same-width recurrence](EqualWidths.md)

For the growing-width claim, primes up to a sufficiently large fixed multiple of \(d\) use the logarithmic-width digit estimate. Its proof is translation uniform: the list of \(d\) target residues for excessive row valuations can be any \(d\) consecutive residues. The remaining demand, after excluding the largest row valuation, is at most \(v_p((d-1)!)\). The digit permutations apply to \(n_r\) and \(n_r+d\). For the factorial square the required carries are twice the window valuation, and the inequality at \(p=2\) is \(2\lambda\log2<1/2\). For the ordinary test the required number is the window valuation itself. In the digit bound for this test one replaces \(2\lambda\log p/(p-1)\) by \(\lambda\log p/(p-1)\); the same ternary and higher-prime margins therefore allow \(\lambda<1/(2\log2)\). The dyadic exceptional count remains \(O(R\exp(-c_\lambda B/\log B))\). A union over \(O(B)\) choices of width and associated right endpoint absorbs the small change between \(\log R\) and \(\log r\); use a slightly larger \(\lambda\) within the stated range. For the remaining primes \(p\le c B^2/D\), (1) and \(z\le p+1\) ensure that either \(e\log p\le B/10000\) or \(b_p\log p\le B/512\) when \(c\) is sufficiently small. This proves the growing result. [Detailed digit concentration and constants](GrowingWidths.md)

## Counting exceptional ranks at fixed widths

For fixed \(d\), (1) leaves just the occupied primes with \(z\ge Z=c_d B^2\) when both thresholds fail. There are at most eight occupied index classes modulo the order of \(\alpha\bmod p\) for any one row: the trace equation has at most two solutions for \(\alpha^{4r}\) in the cyclic norm-one group. The order is a multiple of \(z\), so these indices cost \(O_d(R/z+1)\) per prime. We improve the sum over such ranks using a divisor estimate of Kevin Ford.

Put \(g(v)=(\log(3+v))^\delta(\log\log(10+v))^{3/2}\). For \(Y\ge Z\to\infty\) with \(Y/Z\) bounded by a fixed power of \(\log Z\),
\[
 \sum_{\substack{p\le Y,\ z(p)\ge Z}}\frac1{z(p)}
 \ll \frac{Y/Z}{(\log Z)\,g(Y/Z)}. \tag{2}
\]
To verify this, group \(p\in(P,2P]\) and \(z\in(S,2S]\) dyadically with \(S\ge Z\). Only \(P\gg Z\) occurs. The integer \((p-\chi_p)/z\) is a divisor of \(p-1\) or \(p+1\) between constant multiples of \(v=P/S\). For \(v\) bounded we can use the ordinary prime counting bound. For larger \(v\ll(\log P)^{O(1)}\), Ford's Theorem 6 and Corollary 2 give \(O(P/(\log P\,g(v)))\) such primes, by counting positive shifts and negative shifts separately. Indeed the divisor interval has a fixed ratio and its lower end is at most \(\sqrt{2P+1}\). Multiplication by \(1/S\) gives the contribution \(O(v/(\log P\,g(v)))\). The dyadic sum over \(S\) is dominated up to constants by its term at \(S\asymp Z\): split at the square root of the largest \(v\), using \(g(\sqrt v)\asymp g(v)\) and geometric summation. The same argument sums over \(P\); \(\log P\asymp\log Z\) throughout. This proves (2). [Ford, *The distribution of integers with a divisor in a given interval*, Corollary 2 and Theorem 6](https://www.ford126.web.illinois.edu/wwwpapers/hxyz.pdf#page=12)

For the stated \(Y(B)\), \(g(Y/Z)\asymp (\log_2 B)^\delta(\log_3 B)^{3/2}\). The right side of (2) is \(O_d((\log_3 B)^{-1/2})=o(1)\). The summed interval end errors \(O_d(\pi(Y))\) are \(o(R)\) as well. Since every positive shift is independent and the finitely many small primes pass in density, this proves the first assertion.

## The earlier window ending at the Pell number

For the fixed descending window at \(n_r\), the independent rows use precisely (2). Its dependent rows are \(j=2+49V_\ell^2\) and \(n_r-j=49V_{2r-\ell}V_{2r+\ell}\). The earlier positive lower bound used the event that the parts of each \(2r\pm\ell\) supported on primes through \(Y+1\) are at most \(B/(1024\log\alpha)\). Its joint limiting proportion depends only on \(\log B/\log Y\to1/2\), with \(Y\) polylogarithmic in \(R\). Both facts hold for \(Y(B)\); the proof of the smooth-part law and its uniform floor errors apply unchanged. [Joint smooth-part law and exact constants](QuadraticCutoff.md)

For the density-one claim at the smaller cutoff \(Y=B^{1+o(1)}\), an obstructing dependent row with \(b_p\log p>B/512\) would have \(z\gg B\), from \(p^{b_p}\le V_z<\alpha^z\). But \(z\le p+1\le Y+1\) and \(z\mid 2r-\ell\) or \(z\mid2r+\ell\). For every fixed such shift, the number of \(r\) for which the shifted integer has a divisor in \([cB,Y+1]\) is \(o(R)\). This follows from Ford's Theorem 1(v) applied to integers up to \(3R\): enlarge the upper endpoint to at least \(2cB\), write it as \((cB)^{1+u}\), and note that \(u\to0\). Its upper fraction is \(O(u^\delta/(\log(2/u))^{3/2})\). There are finitely many shifts. The small-initial-power and independent-row estimates handle the remaining primes. To interpret an arbitrary nonmonotone cutoff in \(r\), take the supremum of its exponent error on each dyadic interval, which still tends to zero. [Ford, Theorem 1(v)](https://www.ford126.web.illinois.edu/wwwpapers/hxyz.pdf#page=5)
