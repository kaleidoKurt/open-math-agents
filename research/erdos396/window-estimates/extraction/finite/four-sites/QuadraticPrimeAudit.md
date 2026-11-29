# Two large prime divisors at the fourth site

Write \(C(n)=\binom{2n}{n}\). On the class \(a\equiv23\pmod {3456}\), \(X<a\le2X\), put
\[
m=(a^2-109)/12,\quad q=(m^2-73)/24,\qquad
F_\pm=m+6\pm a=((a\pm6)^2-73)/12.
\]
The four sites are \(q,q+1,q+2,q+3\), and \(24q=F_+F_-\). Each positive quadratic is smaller than \(X^2\) for large \(X\). A prime greater than \(X\) dividing either occurs only once. A deficient prime on that factor means \(v_p(C(q))=0\). The four-site calculation of the fixed class gives a relative lower dyadic proportion greater than \(0.0336240\) passing every other test. The possible deficiencies occur only on these two quadratics and satisfy \(X<p\ll X^{3/2}\). Indeed \(m\equiv11\bmod24\), and \(F_+\equiv16\), \(F_-\equiv18\bmod24\). For \(b=F_\pm/p\), the constant \(b^2/24\bmod1\) is respectively \(2/3,1/2\) since each unit squares to 1 modulo 24. The corrections in (2) have signs minus, plus, respectively, and have size \(O(X^3/p^2)\). Thus both large-prime bits pass once \(p>C X^{3/2}\) for an appropriate fixed \(C\). The square-binomial window at the preceding endpoint uses the same large-prime test. [Small-prime and fixed-class checker](budget.py)

## An unconditional signed upper bound across the whole open range

Let \(I=[u,v]\) lie inside \((1,4/3)\) or \((4/3,3/2)\). For either factor, the upper limiting relative mean of deficient primes with \(\log_X p\in I\) is at most
\[
 2w(I)\int_u^v \frac{dt}{t-1},\qquad
 w(I)=\begin{cases}1/4&I\subset(1,4/3),\\1/2&I\subset(4/3,3/2).\end{cases} \tag{1}
\]
The saving applies on the full sieve level of the complementary-factor argument. It improves the bounds obtainable by counting separate intervals of one sign. [Complementary-factor sieve and its local constants](./LandSignedSieve.md)

To prove (1), switch from \(p\) to \(b=F(a)/p\), where \(b\asymp X^{2-t}\) on a prime exponent slice. Write \(F^*\) for the other quadratic. The fractional parts relevant to failure are
\[
 \frac{q}{p^2}\equiv \frac{b^2}{24}\mp\frac{ab^2}{12F(a)}\pmod 1,
 \qquad \frac{q}{p^3}=\frac{b^3F^*(a)}{24F(a)^2}. \tag{2}
\]
In the lower band both must be below \(1/2\), and in the upper band the second-level mark suffices. At the lower band's interior \(p^4>2q\), and in the upper band \(p^3>2q\).

Condition on a fixed refinement freezing the valuations of the finitely many bad primes, as in the linked sieve. Lost refinements have vanishing relative density as the fixed valuation cap grows. The integer cofactor then differs from its sieved version by a fixed multiple. Put \(b\le X^\beta\) on a fixed thin cofactor slice, with \(\beta<1\). Use the Selberg square with \(d,e\le R=X^{(1-\beta)/2-\eta}\), for fixed small \(\eta>0\). On a cofactor root and one of the further root classes for \(l=[d,e]\), the parameter is an arithmetic progression of step \(\asymp bl\), with constants depending only on the fixed refinement. Its real length in the progression variable is \(H\asymp X/(bl)\gg X^{2\eta}\). The finitely truncated Fourier majorant below allows one to do the entire calculation on a cofactor interval independent of \(a\). Replacing the desired prime interval by the slightly larger cofactor interval changes its endpoints by fixed multiplicative factors, which disappear in the final logarithmic bound.

For \(s=a/X\in[1,2]\), the two nonconstant phases in (2) are respectively
\[
 \mp L_2(s^{-1}+O(X^{-1})),\qquad
 \tfrac12 L_3(s^{-2}+O(X^{-1})),\qquad
 L_2=b^2/X,\quad L_3=b^3/X^2.
\]
The errors have the same bounds after any fixed number of derivatives in \(s\). This follows by expanding the two fixed rational functions where their denominators are bounded away from zero after rescaling. If the second-level Fourier frequency is nonzero, its derivative dominates any present third-level term because \(L_3/L_2=b/X\) tends to zero by a fixed power. If only the third-level frequency is active, it occurs in the lower band. The dominant \(L\) is at least a fixed positive power of \(X\) on each compact slice. The term \(b^2/24\) is constant on the progression.

For any fixed derivative order \(k\), the absolute \(k\)-th derivative in the progression variable is comparable to \(LH^{-k}\), with constant sign for all sufficiently large \(X\). Choose \(k\ge3\) sufficiently large in terms of \(\eta\) that \(LH^{-k}\le X^{-c}\) on every sieve progression. The higher derivative estimate gives a normalized exponential sum \(O(X^{-c'})\) for every fixed nonzero frequency vector, uniformly in the root, \(b,d,e\). Its three terms are bounded by positive powers of \(H^{-1},LH^{-k},L^{-1}\), respectively. Both exponents may depend on the fixed slice, \(\eta\), and the Fourier mode. [Arias de Reyna, explicit derivative theorem](https://arxiv.org/abs/2407.02094)

Majorize the required one- or two-dimensional half-box by a fixed nonnegative trigonometric polynomial of integral at most \(w(I)+\epsilon\). It can be obtained by approximating a continuous nonnegative outer cutoff uniformly and shifting the result upwards. Multiply by the nonnegative Selberg square before expanding it. The zero Fourier mode gives the ordinary sieve upper main term times at most \(w(I)+\epsilon\). For the other finitely many modes the summed progression errors are bounded by
\[
 X^{1-c'+o(1)}
 \sum_{b\le X^\beta}\frac{\nu(b)}b
 \sum_{d,e\le R}\frac{2^{\omega([d,e])}}{[d,e]}
 =o(X).
\]
Here \(\nu(b)\) counts cofactor roots, the sieve weights have absolute value at most one, and each remaining modulus has at most \(2^{\omega([d,e])}\) possible roots on a given cofactor progression. The first sum is \(O(\log X)\) after freezing the finite bad factors. In the second sum the moduli are squarefree, with at most \(3^{\omega(l)}\) pairs of squarefree divisors of least common multiple \(l\). The Euler product for \(\sum_{l\le R^2}\mu^2(l)6^{\omega(l)}/l\) is polylogarithmic. Thus cancellation survives absolute summation. Taking \(X\to\infty\), then removing the margins and refining slices, gives \(2w\int d\beta/(1-\beta)\), which is (1).

For \(4/3<\gamma<3/2\), summing the two branches bounds the loss above \(X^\gamma\) by \(2\log((1/2)/(\gamma-1))\). The transition at \(3/2\), including the fixed multiplier in its cutoff, is covered by the unmarked complementary-cofactor sieve on a strip of arbitrarily small fixed width. Beyond that strip the fixed residues give a carry deterministically. Consequently a relative lower dyadic proportion greater than \(0.00136\) passes all tests except for at most two deficient primes at the single site \(q\), both in \((X,X^{1.492}]\). This uses \(2\log(125/123)<0.032259\) and the verified class budget above.

## The missing prime estimate

Suppose, provisionally, that the true prime incidences per branch have mean measure \(dt/t\) and that their unfrozen digit coordinates have product Lebesgue measure. The expected sum of the two remaining deficiencies is then
\[
 M=\tfrac12\log(4/3)+\log(9/8)=0.2616240718\ldots.
\]
Even this stronger input would exceed the unconditional four-site allowance by more than \(0.22799\). On the earlier six-linear, three-residual pencil the analogous sum is \(\tfrac{11}{12}\log(4/3)+\tfrac76\log(9/8)=0.4011221080\ldots\), above its allowance \(0.336319\). These are conditional model calculations. They establish no lower bound for the arithmetic failure rates. [Earlier three-residual pencil](./LandSixLinear.md)

If \(S_X\) denotes the actual population passing the established small-prime, linear and deterministic tests, one sufficient mixed estimate is
\[
 \limsup_{X\to\infty}\frac{1}{|S_X|}
  \sum_{a\in S_X}\sum_{\pm}\sum_{\substack{p>X,\ p\mid F_\pm(a)}}
  {\bf1}_{v_p(C(q))=0}<1.
\]
It requires no independence between the two signs. Improving the small-prime population sufficiently could also change what a marginal bound would prove.

The two quadratics are translates of one polynomial. Directly identifying the same factor at two different positive parameters would require \(F_+(a)=F_-(a')\), hence \(a'=a+12\), once \(a,a'>6\). The fixed-class check has exactly 48 classes modulo 3456 in which every high sign at all four quadratics passes, precisely \(a\equiv23\bmod72\). Their residues modulo 288 are \(23,95,167,239\). None admits that translation. This excludes literal sharing within those classes. Joint distribution of the two distinct values on one parameter remains possible. [Residue enumeration](budget.py)

For the residuals the raw polynomials have the form \(u^2-73\). Tóth proves prime-root equidistribution for positive nonsquare discriminants. Its absolute error on the prime-population scale is too large to count a shrinking root interval of length \(\asymp X/P\) from that theorem alone when \(P=X^t\), \(t>1\). The modulus also changes within a dyadic interval. Ngô's power bound in Theorem 1.1 is for Weyl sums over all moduli in a fixed progression. [Tóth](https://academic.oup.com/imrn/article-abstract/2000/14/719/667937) · [Ngô](https://arxiv.org/abs/2107.13301)

De la Bretèche and Drappeau treat nonsquare \(D\) of either sign in \(u^2-D\). Their §8.4 does give an unmarked upper-sieve estimate across \(X\le P\le X^2\), with sieve-level exponent below \(\min(1/2,2-t,(32-7t)/50)\) at the Kim–Sarnak value. The test functions on the parameter and modulus have bounded derivatives in normalized dyadic coordinates. The signs in (2) oscillate \(X^{3-2t}\) or \(X^{4-3t}\) times on a switched cofactor slice. The original prime-modulus formulation likewise has a varying, digit-restricted parameter cutoff. An insertion requires a new uniformity argument. Applying their unrestricted-parameter count to a fixed progression by containment also incurs the progression index in its relative upper bound. Grimmelt and Merikoski impose \(a,h\ge1\) in \(au^2+h\) in Theorems 1.2 and 1.4. [De la Bretèche–Drappeau, §§5 and 8.4](https://arxiv.org/pdf/1703.03197) · [Grimmelt–Merikoski](https://arxiv.org/html/2505.00493v2#S1)

Harman's single-polynomial friability bound extends to fixed irreducible quadratics on fixed progressions, as explained in the proof of Proposition 2.10 of Teräväinen. Dartyge, Martin and Tenenbaum's simultaneous positive-density bound for two distinct degree-two factors is at cutoff \(X^{3/2+\epsilon}\). Both primes in the entire unresolved band are permitted by the latter cutoff. A single-factor lower density also supplies no intersection with the other factor or with \(S_X\). [Teräväinen, §6](https://preprint.press.jhu.edu/ajm/sites/default/files/AJM-teravainen-FINAL.pdf) · [Dartyge–Martin–Tenenbaum](https://doi.org/10.1023/A:1015237700066)

## An exact prime-square target on the six-linear family

The earlier pencil has an arithmetically different way to improve its allowance. Write \(d=14185-216c\) for one of its old factors, \(B=-14185\), and take \(R\in[0,Qp)\) representing a parameter class with \(R^2=d+pv\). Away from the fixed ramified primes let \(r\in[0,p^2)\) be its unique Hensel lift satisfying \(r^2\equiv d\bmod p^2\) and \(r\equiv R\bmod p\). For fixed frequencies \(k_2,k_3\), \(k_3\ne0\), the problematic linear slope at \(p=X^t\), \(2/3<t<1\), is
\[
4R(R^2+B)(k_2/p+k_3/p^2)
\equiv-8dk_3\,r/p^2-864ck_2\,r/p+O_{Q,c,k_3}(1/p)\pmod1.
\]
Indeed \(z=(r-R)/p\) satisfies \(v+2Rz\equiv0\bmod p\), so \(Rv\equiv-2dz\bmod p\). The discarded term is exactly \((8d-864c)k_3R/p^2\). Thus a sufficient condition is zero limiting atom at zero for each of these mixed projections of \((r/p^2,r/p)\), under the root-harmonic weights on every fixed interior exponent cell. Take a fixed small neighborhood first, average, and then let its radius tend to zero. On its complement the progression length \(X/(Qp)\) diverges and the linear exponential sum saves that full length up to a fixed constant. The normalized quadratic perturbation is \(O(X^2/p^3)=o(1)\) on trimmed cells. The prime-modulus equidistribution theorem addresses the one coordinate \(r/p\). [Original third-level phase](./LandQuadraticRange.md)

Recovering that coordinate for one old factor decreases the previous upper budget by
\[
 T(1/4)-T(1/6)=\tfrac18\log(5/4)+\tfrac1{16}\log(6/5)>0.0392880 .
\]
Recovery on two of the three old factors would therefore lift the small-prime survivor lower bound past \(0.414895\), exceeding the conditional large-prime benchmark \(0.401123\). Both arithmetic inputs would still have to be proved.
