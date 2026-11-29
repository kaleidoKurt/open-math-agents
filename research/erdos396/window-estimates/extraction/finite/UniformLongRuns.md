# A necessary size bound for every finite certificate in the fifth Erdős 396 reduction

Write \(L=k+1,\ y=\log L,\ c=\log 2\), with natural logarithms. Suppose \(b,T,Y,R,G\) realize the existential conclusion at this \(k\) in Hankyone's registered step \(\mathrm{Erdos396.erdos\_396.R5.H3}\). Set \(m=(b!)^{L^2}\). For all sufficiently large \(L\), every such certificate satisfies
\[
 \begin{aligned}
 \log(b/L)&\ \ge\ \frac{y^2-3y\log y}{16c}-O(y),\\
 \log\!\left(\frac{T}{mL^2}\right)&\ \ge\ \frac{y^2-3y\log y}{8c}-O(y).
 \end{aligned} \tag{1}
\]
The two bounds apply to **one** successful finite height at a given width. At the same height the certificate must test prime factors above the low cutoff in (7) and must supply the distinct, fully verified factorial squares counted in (6). The registered target allows arbitrarily large \(b\) and \(T\), so these constraints leave its truth open. Hankyone proved both inputs to the digit step. [Exact reduction and digit step](https://github.com/lefttosolve2/open-math-agents/blob/62580e4563b652a348a6575ef68f75127add31f0/reductions/Erdos396.erdos_396.R5.lean) · [First merged input](https://github.com/lefttosolve2/open-math-agents/pull/54534) · [Second merged input](https://github.com/lefttosolve2/open-math-agents/pull/54539)

For unrestricted right endpoints the same proof gives a stronger version of the all-prime bound in the [critical-window paper](CriticalMarks.md). For \(n\) uniform on \(X<n\le2X\) the probability of either full factorial divisibility at width \(L\) is at most
\[
 \exp\!\left(-\frac{y^2}{8c}+\frac{3y\log y}{8c}+O(y)\right) . \tag{2}
\]
It holds uniformly in height and width, with infeasible \(L>2\log_2 X+4\) excluded by the binary valuation. Earlier work obtained the same exponent for the upper natural density at fixed width and for a fixed arithmetic progression. The new estimates allow a prescribed growing width and a modulus as large as a fixed power of the height. [Earlier multiband calculation](../../moments/MultibandWindowBound.md) · [Earlier fixed-width result](../../moments/LongRuns.md)

## Uniform estimate on a single finite arithmetic progression

Fix \(\rho_0>0\), and consider \(n\equiv a\bmod m\) in \(X<n\le2X\) with \(m\ge1\) and \(\rho=1-\log m/\log X\ge\rho_0\). For \(L\le C\log X\), the proportion of these \(n\) for which no prime in the bands below divides a row \(n-i,\ 0\le i<L\), with zero carries on doubling that row, is at most
\[
 \exp\!\left(-\frac{\rho}{8c}(y^2-3y\log y)+O_{\rho_0,C}(y)\right). \tag{3}
\]
Primes dividing \(m\) may be omitted. Every tested prime exceeds \(2L\), so a single such zero-carry multiple defeats both tests at \(n\) by carry transport. For \(m=1\), (3) gives (2).

Take \(H\) nearest to \(y/(2c)\), \(w=\lfloor\sqrt H\rfloor\), and \(H-w\le h\le H+w\). Write \(B=\log X,\ D=\log B\). In band \(h\) use only primes in
\[
 h+\tfrac14\le B/\log p\le h+\tfrac34,\qquad p\nmid m .
\]
The reciprocal mass is \(\asymp1/h\) uniformly. Indeed the reciprocal-prime theorem gives \(\log((h+3/4)/(h+1/4))+O(h/B)\), and \(m\le X\) has at most \(O(H)\) prime divisors in the band, all at least \(\exp(B/(H+w+1))\). Let \(Z_h\) count row-prime pairs at zero carries there and put \(\mu_h=L\,2^{1-h}\sum_{p\ {\rm in\ band}}1/p\). For nonnegative integers \(r_h\) with
\[
 \sum_h r_h/h\le\rho-1/H, \tag{4}
\]
the falling factorial moments satisfy, uniformly in all such orders,
\[
 \mathbb E\prod_h(Z_h)_{r_h}
      =\prod_h\mu_h^{r_h}+O(\exp(-D^3)). \tag{5}
\]
Here the expectation is relative to the progression; \(X,L\) are large enough in terms of \(\rho_0,C\). We provide the uniform estimates for growing derivative order.

Use the digit boxes and expansion of the [short-kernel argument](CriticalMarks.md). In a tuple of distinct primes let \(P\) be their product, choose an active \(q\asymp Q\), and set \(P_0=P/q\). The row constraints and \(n\equiv a\bmod m\) form one progression of difference \(mP\). The incremental phase in \(q\) has inverse-power coefficients \(mP_0 b_j\) and an arbitrary linear term. The number of terms is comparable to \(T_*=X/(mP_0Q)\). Condition (4) gives \(T_*\gg X^{1/H}\). If \(s\) is the first active inverse power, \(C_0=mP_0/Q^s\) satisfies \(T_*C_0=X/Q^{s+1}\gg\exp(B/(6H))\) throughout these middle half-bands for large \(H\). Again take cells of ratio \(1+1/(2H)\); the factor lost at a clipped end is bounded absolutely.

Use cutoff degree \(M=\lceil\exp(D^4)\rceil\), kernel parameter \(E_0=\exp(B^{3/4})\), and length \(U=\lceil E_0^3\max(1,C_0^{-1})\rceil\). Thus \(U\ll T_*/E_0\). On the nontrivial differences \(U/E_0\le v<U\) one has
\[
 E_0^2\le vC_0\le Q^{H+w+3}.
\]
Indeed \(mP_0\le X\), \(\log X/\log Q\le H+w+1+o(1)\), and \(E_0^3=Q^{o(1)}\). Use derivative order \(d=H+w+10\). The leading inverse term of this derivative is at least \(vC_0/Q^d\) times an absolute constant on the cell, and at most \(M(3H)^d vC_0/Q^d\). Its maximum and minimum have bounded ratio because \((1+1/(2H))^{s+d}\) is bounded. The subsequent terms relative to it total \(O(M(4H)^{d+2}/Q)=o(1)\). The \(d\)-th derivative therefore has fixed sign and its absolute maximum \(\Lambda\) and minimum \(\lambda_0\) satisfy \(\Lambda/\lambda_0=O(1)\), \(\Lambda\ll Q^{-4}\) and
\(\lambda_0(Q/(2H))^d\gg E_0^2/(2H)^d\).

The explicit derivative estimate has absolute constants below 11, including as \(d\) increases. Its three terms, up to these constants, are
\[
 \left(\frac{\Lambda}{\lambda_0\ell}\right)^{2/2^d},\quad
 \left(\frac{\Lambda^2}{\lambda_0}\right)^{1/(2^d-2)},\quad
 \left(\lambda_0\ell^d\right)^{-2/2^d},
 \qquad \ell=Q/(2H).
\]
Here \(2^d\le B^{1/2+o(1)}\) uniformly because \(L\le C B\). Each term is \(O(\exp(-B^{1/5}))\) for large \(B\). The resonance kernel, its small differences, and the complementary geometric sum then lose at most \(O(\exp(-B^{1/6}))\) per box relative to its crude full count. The number of choices of rows, bands and boxes has logarithm \(O_C(D^2+D\log D)\). For \(r=\sum r_h=O(H)\), the at most \(O(H^2)\) digit coordinates and their bounded Selberg coefficients have total logarithmic cost \(O_C(D^6)\). Both are absorbed by the exponential saving. In bounding a prime box by all integer tuples, its volume times \(T_*\) is \(O(X/m)\) up to \(\exp(O(r))\), as required by the progression normalization. [Arias de Reyna, explicit constants and derivative theorem](https://arxiv.org/html/2407.02094v1)

The zero-frequency main term uses the actual reciprocal-prime masses. Its CRT floor errors, including all row and box choices, are at most \(\exp(O_C(D^2)-B/H)\) by (4). The sum of absolute difference between the majorant product means and the exact volumes, and the corresponding positive excess bound, is \(O(\exp(O_C(D^2+D\log D)-D^4))\). This uses at most \(L^r\) row choices and \((O(\log B))^r\) harmonic mass. Restoring forbidden diagonal tuples on the main-term side costs at most \(\exp(O_C(D^2)-B/(H+w+1))\). These bounds prove (5). The same estimates apply when the dyadic averaging interval has endpoints displaced by at most a fixed integer.

## The zero-event polynomial at growing degree

In each band let \(C_j(z;\mu)\) be the monic Charlier polynomial defined by \(e^{-\mu t}(1+t)^z=\sum_j C_j(z;\mu)t^j/j!\). At zero its value is \((-\mu)^j\), and for a Poisson variable of mean \(\mu\) these polynomials have squared norms \(j!\mu^j\). Take \(k_0=\lfloor\rho(H-1)/4\rfloor-2\) pairs of bands \(H-j,H+j\), allowing repeated \(1\le j\le w\). Denote the resulting set of multiindices by \(\mathcal A\). Each has \(2k_0\) components counted with multiplicity and
\[
 \sum_h \alpha_h/h\le k_0\,\frac{2H}{H^2-w^2}
 \le \frac{2k_0}{H-1}.
\]
Any pair \(\alpha,\beta\in\mathcal A\) therefore satisfies (4) at the orders \(\alpha+\beta\). Write
\[
 K_*=\sum_{\alpha\in\mathcal A}\prod_h\frac{\mu_h^{\alpha_h}}{\alpha_h!},
 \qquad
 F(z)=K_*^{-1}\sum_{\alpha\in\mathcal A}
         \prod_h\frac{(-1)^{\alpha_h}C_{\alpha_h}(z_h;\mu_h)}{\alpha_h!}.
\]
Then \(F(0)=1\), and its squared mean for independent Poisson variables is \(1/K_*\). Comparing the arithmetic squared mean using (5) costs \(O(\exp(-D^3/2))\). To see that this error is uniform, \(K_*\ge1\) for large \(L\) by the bound below. The formula \(C_j(z;\mu)=\sum_t\binom jt(-\mu)^{j-t}(z)_t\) gives coefficient norm at most \((1+\mu)^j\). Multiplying two falling factorials costs at most \(\exp(O(r\log(2r)))\) in coefficient norm, by sorting the overlapping selections. The total over the at most \((2H+1)^{O(H)}\) multiindex pairs is \(\exp(O_C(D^2+D\log D))\) since \(\mu_h\le O(L)\). The square \(F^2\) majorizes the zero-event indicator. [Charlier certificate and earlier bounds](../../moments/CriticalWindow.md)

Uniformly for \(1\le j\le w\),
\(\mu_{H-j}\mu_{H+j}\gg(L2^{-H}/H)^2\). Grouping the multiplicities of the pairs and applying Cauchy–Schwarz to the multinomial sum gives
\[
 K_*\ge(c_0 L2^{-H}/H)^{2k_0}
 \frac{w^{2k_0}}{(k_0!)^2\binom{k_0+w-1}{w-1}}
\]
with absolute \(c_0>0\). Since \(2k_0=\rho H/2+O(1)\), \(w\asymp\sqrt H\), and the logarithm of the binomial denominator is \(O(\sqrt H\log H)\),
\[
 \log K_*\ \ge\frac{\rho H}{2}\big(y-cH-\tfrac32\log H\big)-O_{\rho_0}(y)
  =\frac{\rho}{8c}(y^2-3y\log y)-O_{\rho_0}(y).
\]
The additive error in the zero-event bound is smaller than this exponential upper envelope. This proves (3).

## Applying the estimate at the exact certificate height

Write \(m=(b!)^{L^2}\). Hankyone's merged digit step produces a subset of the \(T\) parameters for which every prime \(p>b\) dividing \(D_L(n)\) divides \(C(n)\), with
\[
 \#S>L\big(\lfloor T/b\rfloor+\lfloor\sqrt{mT}\rfloor+1\big),
 \qquad n=m(t+1)-1,\quad 0\le t<T .
\]
In particular \(T>L^2m\). For large \(L\), discard \(t+1\le T^{1-1/H}\) at relative cost \(O(T^{-1/H}+T^{-1})\). This is smaller than \(\exp(-y^2)\) since \(b>k\) and \(\log m=L^2\log(b!)\). Use dyadic blocks of the remaining \(t+1\), enlarging a last clipped block to a full dyad; the total of all enlarged lengths is \(O(T)\). For such a block of length \(V\gg T^{1-1/H}\), set \(X=mV\). The progression of endpoints is in the dyadic interval shifted by one. Since \(T>m\),
\[
 \rho=\frac{\log V}{\log(mV)}\ge\tfrac12-O(1/H).
\]
Also \(\log b=o(B/(H+w+1))\) uniformly, because \(B=\log X\ge L^2\log(b!)\). Every tested prime exceeds \(b\). If a tested prime divides \(n-i\) with zero carries, \(p>2L\) gives zero carries at \(n\) too. Thus the entire subset \(S\) avoids the counted band failures. Summing (3) on the dyads yields
\[
 \#S/T\le \exp\!\left(-\frac{y^2-3y\log y}{16c}+O(y)\right).
\]
The two separate lower bounds \(\#S>LT/b\) and \(\#S>L\sqrt{mT}\) give (1). The first uses \(\sqrt{mT}\ge1\). Enlarging \(b\) or the search height may accommodate these inequalities; an existence or impossibility proof for all allowed choices remains necessary.

The accompanying Lean theorem applies the merged digit step without changing its hypotheses. If the count of all its one-carry survivors at this height is at most \(T/K\), with integer \(K\ge1\), Lean proves the strict bounds \(LK<b\) and \(m(LK)^2<T\). The analytic estimate establishing suitable \(K\) is the argument above. Its two Lean inputs are exactly Hankyone's H1 and H2. [Lean theorem](lean/CertificateSize.lean)

## How many actual factorial squares a certificate would supply

Let \(Z=mT\). For every certificate of sufficiently large width \(L\), the number of **distinct** right endpoints among \(m(t+1)-1,\ 0\le t<T\), that pass both untruncated width-\(L\) tests is at least
\[
 \left(1-O(1/\log b)\right)L\left(T/b+\sqrt Z\right). \tag{6}
\]
In particular, if R5.H3 is true then for each fixed \(d\ge1\) the number of true width-\(d\) factorial-square starts below \(Z\), divided by \(\sqrt Z\), is unbounded along a sequence of heights. The same holds if a start is counted only when it begins any prescribed fixed number of consecutive width-\(d\) successes. The earlier Lean implication from this step gave infinitely many individual solutions. Here the population bound uses the slack in the square sieve. [Earlier joint implication](../../../factorial-progression/TwoConjectures.md)

Take the set \(S\) supplied by Hankyone's digit step. For \(p>b\), \(p\) is coprime to \(m\). For each \(i<L\), the congruence \(p^2\mid m(t+1)-1-i\) occurs in at most \(T/p^2+1\) parameters. Positivity of the row bounds \(p\le\sqrt Z\). Hence the total loss is at most
\[
 L\sum_{b<p\le\sqrt Z}(T/p^2+1)
 \ll L\left( \frac{T}{b\log b}+\frac{\sqrt Z}{\log Z}\right)
\]
by the prime counting upper bound and partial summation. The accompanying Lean file proves the finite sum bound with floors. Outside this set every large prime occurring in a window appears once because \(p>b\ge L\), and \(S\) guarantees it at least one carry at the right endpoint \(n\). By (1) we have \(b>2L\) at sufficiently large widths, so carry transport proves the width-\(L\) square condition too at every such prime.

For \(p\le b\) the exponent \(a=v_p(m)\) is at least \(L^2\). Each row \(n-i\) has the exact valuation of \(i+1\) since \(v_p(i+1)<a\). Thus the entire product has demand \(v_p(L!)\le L\). For every \(1\le j\le a\) with \(p^j\ge2(L+1)\), the residue of \(n-L\) modulo \(p^j\) is \(p^j-(L+1)\) and gives a carry. This supplies at least \(L^2-\lceil\log_2(2L+2)\rceil\ge2L\) carries for large \(L\), enough for the square. The ordinary test follows either directly or from the square. Subtracting the loss from the strict count for \(S\), with at most \(O(L)\) from floors, proves (6).

A width-\(L\) square at the right endpoint \(n\) gives a square on every subinterval \([v-d,v]\subset[n-L,n]\), by divisibility of the factorials at both ends. Each qualifying parameter thus gives \(L-d+1\) consecutive width-\(d\) starts. The parameter endpoints are \(m\) apart and these blocks are disjoint. Under R5.H3 choose any sequence \(L\to\infty\) and certificates at those widths. Then (6) gives at least \((1-o(1))L\sqrt Z\) disjoint blocks at each resulting height \(Z\), and hence the asserted unbounded ratio even with a fixed run length. Neither (6) nor (1) supplies the certificates whose existence the registered step asks for.

## How low the middle-prime cutoff must be

The registered certificate uses its set \(G\) to handle every divisor above \(Y\). If \(Y\ge2\), a further necessary condition at that **same height** is
\[
 \frac{\log T}{\log Y}\ \ge\
 \frac{y^2-3y\log y}{16(\log2)^2}-O(y). \tag{7}
\]
In particular the large-prime input for \(G\) must start at or below \(T^{(16(\log2)^2+o(1))/(\log L)^2}\). The result allows \(Y=0,1\), when the large-prime input already tests all primes.

Here the distinction between \(S\) and the original \(G\) matters. To bound the size of \(G\) itself, first show that all bands used to prove (3) lie above its cutoff. For any integer \(h=O(y^2)\) consider the half-band \(h+1/4\le\log T/\log p\le h+3/4\). Uniformly for these bands as \(h\to\infty\), all primes exceed \(b\), one has \(p^{h+1}\ge2T\), and the reciprocal-prime mass is \(\gg1/h\). Indeed \(\log T\ge L^2\log(b!)\); the reciprocal-prime remainder \(O(h/\log T)\) is \(o(1/h)\).

For every choice of the integer \(R=R(p)\ge0\) the normalized H3 digit summand before its factor \(L\) is at least \(2^{1-h}/p\) there. When \(R<h\), use \(\lfloor T/p^{R+1}\rfloor+1\ge T/p^{R+1}\) and \(((p+1)/2)^R\ge(p/2)^R\). When \(R\ge h\), the summand before normalization is at least \((p/2)^h\ge 2^{1-h}T/p\). The division by two in the registered expression is exact for the odd primes under consideration. [Exact digit budget in the registered statement](https://github.com/lefttosolve2/open-math-agents/blob/62580e4563b652a348a6575ef68f75127add31f0/reductions/Erdos396.erdos_396.R5.lean#L68)

If \(Y\ge T^{1/(H+w+4)}\), the whole half-band for \(h=H+w+4\) occurs in that budget. The normalized loss is \(\gg L2^{-h}/h\to\infty\), whereas \(|G|/T\le1\). Hence \(Y<T^{1/(H+w+4)}\). On the retained dyads \(V\gg T^{1-1/H}\), every prime used in (3) satisfies
\[
 p\ \ge\ (mV)^{1/(H+w+3/4)}>T^{1/(H+w+4)}>Y
\]
for large \(L\). Consequently the original \(G\), using only its own large-prime hypothesis, also avoids every marked prime in these dyads. Its relative size has the same upper bound \(\exp(-(y^2-3y\log y)/(16c)+O(y))\) as \(S\).

Now put \(v=\log T/\log Y\). If \(v\ge y^2\), (7) already holds. Otherwise take \(h=\lceil v\rceil=O(y^2)\). Its half-band lies in \((b,Y]\). Comparing its normalized digit cost with \(|G|/T\) gives
\[
 L\,2^{-h}/h\ \ll\ \exp\!\left(-\frac{y^2-3y\log y}{16c}+O(y)\right).
\]
Taking logarithms and using \(\log h=O(\log y)\) proves (7). The loss terms alone give only a cutoff on the scale \(T^{O(1/\log L)}\); the stronger square in the denominator comes from bounding the high-prime survivors and the digit expenditure at the same height.
