# The prime range where the binary digits determine the maximum factorial window

Choose an integer \(n\) uniformly from \(X<n\le 2X\), with \(X\) a positive integer tending to infinity. Put \(C(n)=\binom{2n}{n}\), \(D_d(n)=n!/(n-d)!\), \(B=\log X\) and \(K=\log_2 X\). Here \(\log\) is natural and \(\log_2\) is to base two. For \(2\le Y\le X\), let \(M_1(n,Y)\) be the largest \(0\le d\le n\) for which the divisibility \(D_d(n)\mid C(n)\) passes at every prime \(p\le Y\). Define \(M_2(n,Y)\) the same way for \((n!)^2\mid(2(n-d))!\). Both tests use the same right endpoint \(n\).

**Theorem.** Suppose \(u\to\infty,\ B2^{-u}/u\to0\), and \(2\le Y=X^{1/u}\). With probability tending to one, simultaneously for \(e=1,2\),
\[
 M_e(n,Y)=M_e(n,2)=s_2(n)/e+O(\log K),
\]
where \(s_2\) counts ones in binary. In particular one may use \(u=\log_2 B-\log_2\log B+\omega(X)\) for any \(\omega(X)\to+\infty\) consistent with \(Y\ge2\). The standardized pair
\[
 \left(\frac{2M_1-K}{\sqrt K},\,\frac{4M_2-K}{\sqrt K}\right)
 \quad\Longrightarrow\quad (Z,Z),\qquad Z\sim N(0,1).
\]
Thus even the exact integer at which each truncated test first fails is determined by the prime two for almost every right endpoint. An obstruction above \(Y\) can shorten either full window.

There is also an explicit first moment at the edge of this range. Let \(d\asymp B\), let \(d2^{-u}/u\) stay bounded above and away from zero, and set \(H=\lfloor u\rfloor,\ \theta=u-H\). The expected number of primes \((\log X)^2<p\le X^{1/u}\) at which the width-\(d\) test fails is
\[
 (1+o(1))\,d\,\frac{2^{1-H}}H(2-\theta). \tag{1}
\]
Both tests have exactly the same failing primes in this range. The first moment alone leaves the probability of having no failures at this transition unresolved.

The binary critical windows for primes through twice the width were established in the earlier aligned-window analysis. The moving cutoff and (1) extend that calculation. Ford and Konyagin treated all primes at a single site and Pomerance proved the all-prime logarithmic-width result for the first power of the *rising* product at its left endpoint. [Ford and Konyagin](https://arxiv.org/abs/1909.03903) · [Pomerance, Theorem 1](https://math.colgate.edu/~integers/aa47/aa47.pdf)

## The small odd primes have spare carries

Write \(\kappa_p(b)=v_p(C(b))\). The required inequalities are \(v_p(D_d(n))\le\kappa_p(n)\) for \(e=1\), and \(2v_p(D_d(n))\le\kappa_p(n-d)\) for \(e=2\). Each original factorial test is monotone in \(d\) at fixed \(n,p\). For each \(e\) take \(d=\lceil K/(2e)+K^{2/3}\rceil\) in this part. Choose a position \(i\) maximizing \(v_p(n-i)\) among \(0\le i<d\). Every other position \(j\) has \(v_p(n-j)\le v_p(i-j)\), since \(n-i,n-j\) are divisible by the smaller of their two powers. It follows that
\[
 v_p(D_d(n))\le v_p((d-1)!)+\max_{0\le i<d}v_p(n-i).
\]
For any fixed small \(\epsilon>0\), the maximum exceeds \(\epsilon B/\log p\) with probability at most \(d(X^{-\epsilon}+X^{-1})\), by counting multiples. Sum this over \(p\le B^2\).

The \(k=\lfloor(1-\epsilon)B/\log p\rfloor\) low digits of either endpoint \(n,n-d\) have total variation distance at most \(p^k/X\le X^{-\epsilon}\) from independent uniform digits. By Kummer, the number of carries within these digits lower bounds \(\kappa_p\). At \(p\ge5\), each digit exceeding \(p/2\) forces one carry and has probability at least \(2/5\). At \(p=3\), use disjoint blocks of three digits and start each block with incoming carry zero. Their independent contributions lower bound the true total. Within one block the successive carry probabilities are \(1/3,4/9,13/27\), giving \(34/81\) carries per digit on average. The required demand in units \(B/\log p\) is at most
\[
 \frac{\log p}{2\log2\,(p-1)}+e\epsilon+O(K^{-1/3})
\]
uniformly, since \(\log p/(p-1)\) decreases. At \(3\) the first term is less than \(34/81\); for \(p\ge5\) it is at most \(\log5/(8\log2)<2/5\). Choose \(\epsilon\) to preserve both margins. Hoeffding's inequality for the independent bounded blocks makes the remaining failure probability \(O(\exp(-cB/\log p))\). Summing these errors and the digit and valuation errors over all \(3\le p\le B^2\) costs \(o(1)\).

## Counting the moving primes

For \(p>B^2>2d\) at most one of \(n-i\), \(0\le i<d\), is divisible by \(p\). If there is none, the prime passes. If there is one, the product \((2n)!/(2(n-d))!\) contains just \(2(n-i)\) as a multiple of \(p\). Consequently
\[
 \kappa_p(n)=\kappa_p(n-d)-v_p(n-i)=\kappa_p(n-i).
\]
The last equality follows because adding \(i<p/2\) to a multiple of \(p\) preserves the carries of doubling. Both tests now require \(v_p(n-i)\le\kappa_p(n-i)\). Summing multiples of \(p^2\) bounds the expected number of repeated factors by
\[
 O\left(d\sum_{p>B^2}p^{-2}+d\,\pi(Y)/X\right)=o(1).
\]
Thus we may count the pairs \((i,p)\) for which \(p\mid n-i\) and doubling \(n-i\) in base \(p\) produces zero carries.

For \(h=\lfloor B/\log p\rfloor\), the \(h-1\) digits immediately above the terminal zero must lie in \([0,(p-1)/2]\). They repeat in blocks of \(p^h\) integers. Each complete block has \(((p+1)/2)^{h-1}\) multiples of \(p\) meeting these tests, and \(p^h\le X\). For each row this bounds the probability by
\[
 \ll \frac{1}{p}\left(\frac{p+1}{2p}\right)^{h-1}\ll \frac{2^{-h}}p,
\]
uniformly since \(h/p=o(1)\). On the band \(X^{1/(h+1)}<p\le X^{1/h}\) the reciprocal prime sum is \(O(1/h+h/B)\), by the reciprocal-prime estimate \(\sum_{p\le x}1/p=\log\log x+c+O(1/\log x)\). For \(h\le\sqrt B\) this is \(O(1/h)\). All larger \(h\) cost \(O(2^{-\lfloor\sqrt B\rfloor}\log B)\) per row. Summing the geometric series bounds the chance of any moving-prime failure by \(O(d\,2^{-u}/u)+o(1)\). If \(Y<B^2\) the small-prime argument already covers it. [Rosser and Schoenfeld, Theorem 5](https://doi.org/10.1215/ijm/1255631807)

For the more precise (1), \(u\asymp\log B\). For \(H\le h\le2H\) keep primes satisfying \(p^h\le X/B^4\) and \(p^{h+1}\ge4XB^4\). The high digit of every \(n-i\) is then less than \(p/2\). Counting complete blocks yields, uniformly in \(i,p,h\), the probability
\[
 \frac1p\left(\frac{p+1}{2p}\right)^{h-1}
 \left(1+O(B^{-4})\right)=(1+o(1))\,\frac{2^{1-h}}p .
\]
The two discarded edges in each band have total reciprocal-prime mass \(O((h+\log B)/B)\) by the same reciprocal-prime estimate. The upper bound \(O(2^{-h}/p)\) applies there. Bands above \(2H\) contribute \(o(2^{-H}/H)\) per row. The truncated first band contributes reciprocal-prime mass \(\log((H+1)/u)+O(H/B)\); the subsequent bands contribute \(\log((h+1)/h)+O(h/B)\). Hence the weighted sum per row is
\[
 2^{1-H}\left(\frac{1-\theta}{H}
 +\sum_{j=1}^\infty\frac{2^{-j}}{H+j}+O(H^{-2})\right)
 +o(2^{-H}/H).
\]
The geometric sum equals \(H^{-1}+O(H^{-2})\). Each prime divides at most one row, and repeated factors have total expected cost \(o(1)\). This proves (1).

## The binary maximum

Exactly \(v_2(D_d(n))=d+s_2(n-d)-s_2(n)\) and \(\kappa_2(b)=s_2(b)\). With probability \(1-o(1)\), simultaneously for all \(d\le 2K\), subtracting \(d\) leaves all but the low \(m=\lceil3\log_2 K\rceil\) binary digits unchanged. The exception is contained in \(n\bmod2^m<2K\), of probability \(O(K/2^m+2^m/X)\). Accordingly both binary tests have margin \(s_2(n)-ed+O(\log K)\) throughout this range.

The low \(\lfloor K-K^{1/3}\rfloor\) binary digits have total variation distance \(O(2^{-K^{1/3}})\) from independent fair bits. The remaining digits contribute at most \(O(K^{1/3})=o(\sqrt K)\). Thus \((2s_2(n)-K)/\sqrt K\) tends to the standard Gaussian and \(s_2(n)=K/2+O_{\mathbb P}(\sqrt K)\). Using monotonicity on either side of \(s_2(n)/e\) now gives the asserted \(O(\log K)\) width bound; with probability tending to one both binary maxima lie below their respective \(d=\lceil K/(2e)+K^{2/3}\rceil\). All tested odd primes pass at these latter widths with probability tending to one, so they pass at the exact binary maxima as well. This proves equality and the joint limit.

The finite replay compares the exact binary margins and factor-transport identities to independent Legendre valuations. It also compares direct prime-failure counts to the digit-block counts for finite intervals. [Standalone arithmetic checks](moving_width.py)

