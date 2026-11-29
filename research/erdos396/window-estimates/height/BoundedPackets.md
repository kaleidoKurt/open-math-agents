# A fixed number of ordinary witnesses in a translated interval

Write \(D_K(n)=n(n-1)\cdots(n-K+1)\) and \(C_n=\binom{2n}{n}\). Fix \(L\ge1\), a finite \(C>0\), and put
\[
A=\sum_{h\ge1}2^{1-h}\log(1+1/h)=1.0156678457\ldots,\qquad m=\lfloor LA\rfloor+1 .
\]
Suppose that for arbitrarily large \(K\), an interval of diameter at most \(\exp(CK)\) contains \(m\) ordinary endpoints \(n\) satisfying \(D_K(n)\mid C_n\), any two at least \(L\) apart. Then infinitely many \(a\) satisfy \(((a+L)!)^2\mid(2a)!\). The interval may be translated to any height. The number \(m\) is independent of \(C\).

At \(L=19\), 20 separated endpoints suffice. Another sufficient condition at that width is an interval containing any 362 distinct endpoints, since greedy left-to-right selection loses at most 19 integers per selected point. A 20-term arithmetic progression of endpoints suffices even if its step is initially smaller than 19. Each assertion requires such configurations at unbounded source widths.

## Proof

Order the endpoints \(n_{i,s}\) in each interval, indexed by widths \(K_s\to\infty\). Pass to a common subsequence on which each pairwise difference is constant or tends to infinity. Each endpoint tends to infinity since \(0=D_K(n)\) cannot divide \(C_n>0\) for \(n<K\). If some pair has constant separation \(q\ge L\), both endpoints are width-\(4q\) witnesses for all large \(s\) by downward divisibility. The [two-endpoint theorem](https://github.com/kaleidoKurt/open-math-agents/blob/999438bde08668501158f283336e90a86c82ab9b/research/erdos396/window-estimates/extraction/finite/PairedEndpoints.md) gives the square of width \(q\) there and factorial divisibility then gives the width-\(L\) square.

Suppose all differences tend to infinity. Refine once for the finitely many endpoint sequences so that every \(n_{i,s}\) converges \(p\)-adically at each prime, and every fixed shifted binomial valuation has a limit in \(\mathbf N\cup\{\infty\}\). Let \(E_i\) be the odd primes for which \(n_{i,s}\to j_{p,i}+1/2\), with \(j_{p,i}\) a nonnegative integer and \(v_p(C_{n_{i,s}-j_{p,i}-1})=0\) eventually. The local binomial recurrence gives, for each such fixed prime,
\[
 v_p(2n_{i,s}-2j_{p,i}-1)\ \ge\ K_s/(p-1)-O_{p,i}(\log(2K_s)).
\]
Indeed all the other fixed-offset factors of that recurrence have nonzero \(p\)-adic limits, while \(K_s!\mid C_{n_{i,s}}\). [Recurrence and depth bound](ExtractionReview.md)

For \(i>j\) put \(\Delta_s=n_{i,s}-n_{j,s}\to\infty\). For every \(p\in E_i\cap E_j\) the same depth lower bound applies to \(\Delta_s-c_p\), with fixed integer \(c_p=j_{p,i}-j_{p,j}\), since \(p\) is odd. For a finite set \(F\) of these primes, apply the rational \(p\)-adic Subspace Theorem to \((\Delta_s,1)\), taking \(X,Y\) at infinity and \(X-c_pY,Y\) at each \(p\in F\). If \(\sum_{p\in F}\log p/(p-1)>C\), then for some fixed \(\epsilon>0\) the product
\(\Delta_s\prod_{p\in F}|\Delta_s-c_p|_p\) is at most \(\Delta_s^{-\epsilon}\) for all large \(s\), since \(\log\Delta_s\le CK_s\). The vectors would lie on finitely many proper rational lines, each containing at most one vector \((\Delta_s,1)\) of distinct height. This contradicts \(\Delta_s\to\infty\). Consequently
\[
 \sum_{p\in E_i\cap E_j}\frac{\log p}{p-1}\le C .
\]
In particular every pairwise overlap has finite prime reciprocal sum. Inclusion-exclusion and Mertens' theorem give
\[
\sum_i\sum_{\substack{p\le Y\\p\in E_i}}\frac1p\le \log\log Y+O(1).
\]
The sum of the \(m\) lower harmonic prime densities is therefore at most one. Some \(E_i\) has lower density at most \(1/m<1/(LA)\). The [harmonic extraction theorem](HarmonicExtraction.md) gives infinitely many width-\(L\) squares along a fixed shift of this very sequence.

For \(m\) consecutive terms of a positive-step arithmetic progression, if the steps are unbounded along a subsequence the spacing assumption eventually holds. Otherwise some step occurs infinitely often. Its endpoint separation is at least \(m-1=\lfloor LA\rfloor\ge L\); the fixed-separation case applies.

Thus failure of width-\(L\) infinitude would bound the ordinary population in **every** interval of diameter \(\exp(CK)\) by \(L\lfloor LA\rfloor\), for all sufficiently large \(K\) depending on \(C,L\). The two-endpoint lemma has a Lean proof; the population and harmonic estimates have conventional proofs. No population of the size required by the theorem is currently known at cofinal widths. [The rational \(p\)-adic Subspace Theorem, Schlickewei's formulation](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf)

## Polynomial configurations at arbitrary height

The same fixed number \(m\) of ordinary endpoints also suffices with no diameter or height constraint in either of these configurations.

* \(n_{i,s}=a_i t_s+b_i\), with positive integral slopes having distinct 2-adic orders and fixed integer intercepts. One example takes \(t_s,2t_s,\ldots,2^{m-1}t_s\).
* \(n_{i,s}=F_i(t_s)\), where the \(F_i\) are nonconstant integer polynomials with odd leading coefficients, and any two either have different degrees or have nonproportional vectors of nonconstant coefficients over \(\mathbf Q\). Examples include \(t_s,t_s^2,\ldots,t_s^m\) and \(t_s^2,(t_s+1)^2,\ldots,(t_s+m-1)^2\).

In both cases all \(m\) endpoint tests must hold at a common parameter for arbitrarily large \(K\). At width 19 the second criterion needs a block of 20 consecutive squares passing the ordinary tests. The gaps between these squares can exceed \(\exp(CK)\) for every fixed \(C\).

Pass to a subsequence on which the parameter has a limit in every \(\mathbf Z_p\). In each configuration the \(E_i\) are now pairwise **disjoint**. For the affine configuration, membership in both \(E_i,E_j\) would identify the same \(p\)-adic limit with the two rationals \((2j_{p,i}+1-2b_i)/(2a_i)\) and \((2j_{p,j}+1-2b_j)/(2a_j)\). These rationals have different 2-adic orders and hence cannot be equal in any \(\mathbf Q_p\).

For the polynomial configuration, the limiting parameter would be a common root of
\[
 P_i(T)=2F_i(T)-(2j_{p,i}+1),\qquad P_j(T)=2F_j(T)-(2j_{p,j}+1).
\]
Each \(P_i\) is irreducible over \(\mathbf Q\). Its reversed polynomial has odd leading coefficient, even lower coefficients and constant coefficient twice an odd integer, so Eisenstein's criterion applies at 2 (dividing out odd content preserves the criterion). Reversal preserves rational irreducibility here since both end coefficients are nonzero. A common root in \(\mathbf Q_p\) would force two proportional rational polynomials. The hypotheses exclude this. The harmonic extraction theorem therefore applies by precisely the same sum-of-densities argument. The polynomial and affine conclusions use no Subspace Theorem.

There is a stable version of the affine result. Permit the \(n_{i,s}\) to vary subject only to \(\max_{i,j}|a_i n_{j,s}-a_j n_{i,s}|\le \exp(CK_s)\) for fixed slopes of distinct 2-adic orders. For each pair first divide both slopes by their greatest common divisor. If their resulting integral difference is constant, singularity at both would equate an odd integer to twice this constant, since one normalized slope is even and the other odd. If its absolute value tends to infinity, the same Subspace Theorem argument as above applies to twice the integral difference. Its shift at each joint exceptional prime is the fixed integer \(a_i(2j_{p,j}+1)-a_j(2j_{p,i}+1)\) with the normalized slopes. Fixed slope factors only change fixed-prime constants. Sign and the factor 2 in the archimedean height have no effect on the limiting bound. Thus the pairwise reciprocal overlaps remain finite and width-\(L\) infinitude follows again.

## Short intervals of polynomial parameters

Fix an integer polynomial \(F\) of degree \(D\ge2\) with odd leading coefficient. A further sufficient condition is the presence of just \(m\) distinct integers \(t_{i,s}\) in a common interval of diameter \(\exp(CK_s)\) such that **all** \(F(t_{i,s})\) are ordinary width-\(K_s\) endpoints. The parameters need no minimum spacing, and their sizes may be arbitrarily larger than the diameter. Thus, for width 19, 20 square roots in such an interval suffice if their squares are true descending witnesses. This uses a bound on the gaps between the roots, which can be much smaller than the gaps between the squares.

Consider a pair of parameters with positive difference \(g_s\). For a fixed shared exceptional prime \(p\), write \(b_i=2j_{p,i}+1\), \(b_j=2j_{p,j}+1\) and form
\[
 R_p(Y)=\operatorname {Res}_T\big(2F(T)-b_i,\;2F(T+Y)-b_j\big)\in\mathbf Z[Y].
\]
The integers \(b_i,b_j\) depend on \(p\). For every fixed integer \(g>0\), \(R_p(g)\ne0\). Indeed both polynomials at \(g\) are irreducible over \(\mathbf Q\) by the reversed Eisenstein test. Their leading coefficients agree and their difference is nonconstant because \(D\ge2\). This also proves that \(R_p(Y)\) is a nonzero polynomial. Its degree in \(Y\) is at most \(r=D^2\), either from the product over the \(D\) roots of the first polynomial or from the resultant determinant.

The integral Bézout identity for the resultant expresses \(R_p(Y)\) as an integer-polynomial combination of the two entries. Evaluate at \(Y=g_s,T=t_{i,s}\), indexing \(t_{j,s}=t_{i,s}+g_s\). Their depths therefore give
\[
 v_p(R_p(g_s))\ \ge\ K_s/(p-1)-O_{p,i,j}(\log(2K_s)).
\]
If \(g_s\) is constant on the common subsequence, this is impossible at every shared exceptional prime. Otherwise take \(g_s\to\infty\). For a finite set \(S\) of shared primes apply the Subspace Theorem to the primitive integer vector \(x_s=(1,g_s,\ldots,g_s^r)\). Use the coordinate forms at infinity. At \(p\in S\) replace one coordinate form by the coefficient form for \(R_p\), choosing any index whose coefficient in \(R_p\) is nonzero. The forms there are independent. All unaltered coordinate factors have \(p\)-adic absolute value at most one. The archimedean product is \(g_s^{r(r+1)/2}\) and \(\|x_s\|_\infty=g_s^r\). Hence
\[
\sum_{p\in S}\frac{\log p}{p-1}\le \frac{r(r+1)}2\,C.
\]
If the inequality failed the product of forms would be at most \(\|x_s\|_\infty^{-\epsilon}\) for a fixed \(\epsilon>0\) on the tail. Each of finitely many proper rational exceptional subspaces meets this moment curve in only finitely many distinct \(g_s\), a contradiction. All pairwise overlaps again have convergent reciprocal sums. The harmonic argument finishes the proof.
