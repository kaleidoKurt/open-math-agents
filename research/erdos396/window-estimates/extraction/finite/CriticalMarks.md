# Long successful factorial windows are rarer than any inverse power of their width

For a positive integer \(n\), write \(C(n)=\binom{2n}{n}\), \(D_d(n)=n!/(n-d)!\), and let \(M_1(n)\) and \(M_2(n)\) be the largest \(0\le d\le n\) for which \(D_d(n)\mid C(n)\) and \((n!)^2\mid(2(n-d))!\), respectively. Sample \(n\) uniformly from the integers \(X<n\le2X\). Throughout, \(B=\log X,\ K=\log_2 X\), where \(\log_2\) denotes the base-two logarithm.

**All primes.** For every fixed \(A>0\), uniformly over integers \(X,L\ge1\),
\[
 \Pr\{\max(M_1(n),M_2(n))\ge L\}\ \ll_A (1+L)^{-A}. \tag{1}
\]
In particular the two full maximum widths have uniformly bounded moments of every fixed order. This places a quantitative restriction on witnesses for both Erdős problems. A companion result sharpens the exponent and applies it at the exact height of a certificate in Hankyone’s registered reduction. [Uniform bound and finite certificates](UniformLongRuns.md) An arbitrarily sparse sequence of witnesses of unbounded width would satisfy (1).

**The first failing prime tests.** Suppose \(L\to\infty,\ L=O(B)\). Write \(H=\lfloor u\rfloor,\ \theta=u-H\), take \(u\to\infty\), and suppose
\[
 L w(u)\to\lambda\in(0,\infty),\qquad
 w(u)=\frac{2^{1-H}(2-\theta)}H,\qquad Y=X^{1/u}. \tag{2}
\]
For \(i\ge0\) mark position \(i/L\) once for every prime \(B^2<p\le Y\) with \(v_p(n-i)>v_p(C(n-i))\), on any bounded interval of positions. Counts in any fixed finite collection of disjoint bounded intervals converge jointly to independent Poisson variables with respective means \(\lambda\) times their lengths. They are also asymptotically independent of the standard Gaussian limit of \((2s_2(n)-K)/\sqrt K\), where \(s_2\) counts ones in binary.

Let \(M_e(n,Y)\) denote the same maximum when testing only primes through \(Y\). If \(K/L\to\tau\in(0,\infty]\), then
\[
 (M_1(n,Y)/L,\ M_2(n,Y)/L)
 \ \Longrightarrow\ (\min(\tau/2,E),\ \min(\tau/4,E)), \tag{3}
\]
where the *same* \(E\) has exponential distribution of rate \(\lambda\). For instance, at \(L=\lfloor K/2\rfloor\) the probabilities that the exact binary maxima survive all tests through \(Y\) tend respectively to \(e^{-\lambda}\) and \(e^{-\lambda/2}\). The first moment of the primes at (2) and the binary maximum below the transition are calculated in the preceding paper. All proofs here are conventional mathematical arguments. [First moment and binary theorem](MovingWidth.md) · [Ford and Konyagin's single-site density theorem](https://arxiv.org/abs/1909.03903)

Earlier work of this team gave the Poisson limit by first fixing the cutoff exponent and width, letting height tend to infinity, and only then increasing the width. It also gave a stronger numerical bound for the upper natural density at each fixed width. Here the height and width may grow together at every prescribed rate up to logarithmic width. The mixed Gaussian law and the distribution of both maximal widths use that uniformity. [Earlier critical-window law](../../moments/CriticalWindow.md) · [Earlier long-run bound](../../moments/LongRuns.md) · [Fixed-parameter digit estimate](../../moments/WindowMoments.md)

## The prime bands and their factorial moments

Put \(D=\log B\). Fix a parameter \(H\to\infty\) with \(H=O(D)\). For each integer \(H\le h\le2H\) choose one interval of primes in the band \(h=\lfloor B/\log p\rfloor\), meaning that its endpoints are fixed for the current \(X\). Retain primes satisfying
\[
 X/p^h\ge \exp(D^6),\qquad p^{h+1}/X\ge \exp(D^6).
\]
Denote their union by \(\mathcal P\) and put \(\sigma=\sum_{p\in\mathcal P}2^{1-h(p)}/p\), using the actual prime sum at the given height. For each of finitely many disjoint sets \(I_j\subset[0,CL]\cap\mathbb Z\), let \(Z_j\) count pairs \(i\in I_j,\ p\in\mathcal P\) with \(p\mid n-i\) and no carry on doubling \(n-i\) in base \(p\).

For any fixed orders \(r_j\ge0\), every \(A>0\), and \((z)_r=z(z-1)\cdots(z-r+1)\), we claim
\[
 \mathbb E\prod_j (Z_j)_{r_j}
     =\prod_j(|I_j|\sigma)^{r_j}+O_A(B^{-A}). \tag{4}
\]
Constants can depend on the fixed orders, the number of sets, the bounds on \(H/D,L/B\), and \(C\). The error is absolute. In particular it also applies when \(|I_j|\sigma\) grows. We give a uniform Fourier estimate because the number of digit positions grows with \(X\).

Expand the left side in ordered prime and row choices. Eventually \(p>2CL+B^2\), so one prime cannot hit two different rows. Repeating the same row and prime is excluded by the falling factorial and disjointness. For distinct primes \(p_1,\dots,p_r\), CRT puts \(n\) in one progression of common difference \(P=\prod p_i\). Kummer's formula says that zero carries at row \(i_\ell\) occurs precisely when all \(h(p_\ell)-1\) fractions
\[
 \{(n-i_\ell)/p_\ell^{j+1}\},\qquad 1\le j<h(p_\ell),
\]
are less than \(1/2\). The level-one residue vanishes and the trim ensures no higher level can carry. Each fraction supplies one half-interval test. [Kummer's carry formula and finite checks](MovingWidth.md)

## A uniform estimate for each nonzero prime frequency

Fix a large constant \(N\) and let every Fourier frequency have absolute value at most \(M=\lceil B^N\rceil\) in the prime coordinates. Allow an additional arbitrary linear phase \(e(\beta n)\), where \(e(t)=\exp(2\pi it)\). Choose one prime \(q\) having at least one nonzero frequency. Holding the other primes fixed, write \(P_0=P/q\). For any starting point of the CRT progression, the character along it is geometric with step \(e(F(q))\), where
\[
 F(q)=a q+P_0\sum_{j\ge1} b_j q^{-j}.
\]
Here \(a\) includes the other frequencies and \(\beta\), and is independent of \(q\). Its size is irrelevant. The constant phase at the starting point can depend on the offsets and all primes.

Partition each band into cells of ratio \(1+1/(2H)\), starting at a band endpoint. The number of cells in each prime variable is \(B^{O(1)}\). In a cell starting at \(Q\) put \(s=\min\{j:b_j\ne0\}\), \(C_0=P_0/Q^s\), \(T=X/(P_0Q)\), and
\[
 E_0=\exp(D^3),\qquad U=\lceil E_0^3\max(1,C_0^{-1})\rceil .
\]
One has \(T\ge X^{1-o(1)}\), and \(TC_0=X/Q^{s+1}\gg\exp(D^6)\) for any cell meeting the retained set. Thus \(U\ll T/E_0\). The full cell has length \(Q/(2H)\), and \(Q\ge\exp(B/(2H+1)-1)\). Extending a last clipped cell to its full length multiplies \(q^{s+1}\) by at most a constant.

When \(\|F(q)\|>1/(4U)\), the progression sum is \(O(U)\). The number of remaining integers \(q\) in the full cell is bounded by
\[
 \frac{c}{U^2}\sum_{q\ {\rm in\ cell}}
       \left|\sum_{t=1}^U e(tF(q))\right|^2 . \tag{5}
\]
This positive upper bound lets us count all integers at this stage. On expanding the square, the diagonal and differences \(1\le v<U/E_0\) cost \(O(E_0^{-1}+U^{-1})\) as a fraction of the cell. At \(v\ge U/E_0\), \(E_0^2\le vC_0\le Q^{2r+2}\) for large \(X\). The upper bound uses \(P_0\le Q^{(2+o(1))(r-1)}\) and \(E_0=Q^{o(1)}\).

Take \(k=4r+10\). On the full cell the \(k\)-th derivative of \(vF\), in absolute value, is between constant multiples of
\[
 \Lambda_0=|b_s|\,s(s+1)\cdots(s+k-1)\,vC_0/Q^k
\]
and has fixed sign. The linear term vanishes, the first inverse power varies by a bounded factor on the cell, and the sum of all subsequent differentiated terms divided by the first is \(O_{k,N}(MH^{k+1}/Q)=o(1)\). In the explicit derivative estimate, the first term is a negative power of the cell length. The second tends to zero as a negative power of \(Q\), since \(\Lambda_0\le B^{O_{r,N}(1)}Q^{2r+2-k}\). For the third use \(\Lambda_0 (Q/(2H))^k\gg E_0^2/H^k\). The normalized exponential sum over the cell is \(O_{r,N}(E_0^{-c_r})\) for some fixed \(c_r>0\). The same sign change works with the negative phase if necessary. [Arias de Reyna, explicit derivative estimate, equation (2)](https://arxiv.org/html/2407.02094v1)

It follows from (5) that the proportion of resonant integers in the full cell is \(O_{r,N}(E_0^{-c'_r})\). For these use the trivial progression bound \(O(T)\), and elsewhere use \(O(U)\). Enlarging a clipped cell only for this upper bound causes no difficulty. There are at most a constant times the product of their cell lower endpoints choices of all other primes. Multiplying by the length bound for the \(q\) cell and \(T\) costs \(O_r(X)\) per box. After division by \(X\) and summation over boxes the total error from one nonzero prime frequency, uniformly in \(\beta\) and in the row choices, is \(B^{O_r(1)}E_0^{-c'_r}\). This use of a short kernel in (5) keeps the derivative order fixed even when the digit count grows.

## Squeezing the digit boxes

Use the periodic Selberg majorant and minorant of degree \(M\) for a half interval, with means \(1/2+O(1/M)\) and \(1/2-O(1/M)\), bounded Fourier coefficients, and nonnegative majorant. For \(t=O_r(D)\) coordinates the product of majorants is an upper bound. Its excess over the desired indicator is at most the sum of \(t\) products having a majorant-minus-minorant at one position and majorants elsewhere. This remains a valid bound if the indicator takes either endpoint convention. [Vaaler, *Some extremal functions in Fourier analysis*](https://doi.org/10.1090/S0273-0979-1985-15349-2)

There are at most \((2M+1)^t=\exp(O_{r,N}(D^2))\) frequencies per product, and the sum of their absolute coefficients has the same bound. The previous error absorbs them, the choices of bands, and the \(O(B^r)\) row choices. For the zero frequency, counting the CRT progression gives \(X/P+O(1)\). The floor errors cost at most \(B^{O_r(1)}X^{-1+r/H}\). The error in replacing the constant term by \(2^{-t}\), or in using the excess bound, is \(O_r(D/M)\) before summing weights. The reciprocal mass of all prime tuples is at most \(O((\log B)^r)\). Thus choosing \(N\) sufficiently large in terms of \(A,r\) makes all errors \(O_A(B^{-A})\). The sum with repeated primes reinserted on the main-term side differs by \(O_A(B^{-A})\), since \(\sum_{p\in\mathcal P}p^{-2}\ll\exp(-B/(2H+1))\). The resulting product of sums is exactly the right side of (4).

## From the moments to the actual tests

For (2) take the whole truncated bands up to \(X^{1/u}\). The expected number of genuine failing primes missed by \(Z_j\), summed over \(O(L)\) rows, tends to zero. Indeed the bound for repeated factors is \(O(L/B^2+L\pi(Y)/X)=o(1)\). The bands with \(h>2H\) cost \(O(L2^{-2H}/H+L2^{-\lfloor\sqrt B\rfloor}\log B)=o(1)\). Each pair of removed edges has reciprocal-prime mass \(O((D^6+h)/B)\), and the probability per row and prime is \(O(2^{-h}/p)\) for a zero-carry multiple. Consequently the edges cost \(O(L2^{-H}(D^6+2H)/B)=o(1)\). The same band calculation as for the first moment gives \(\sigma=(1+o(1))w(u)\), also when \(L=o(B)\); the errors above are uniform under (2). The proof uses the reciprocal-prime theorem only on intervals with logarithmic size at least \(B/(2H+1)\). [Detailed first-moment calculation](MovingWidth.md)

For \(I_j=\{i:i/L\in J_j\}\) in disjoint bounded intervals, (4) tends to the joint factorial moments of independent Poisson variables of means \(\lambda|J_j|\). This law is determined by its moments. The omitted events have probability \(o(1)\), so the limiting distribution applies to the actual prime counts. No bound on higher moments of the omitted events is used.

In the binary maximum calculation, every odd prime \(p\le B^2\) passes simultaneously at the maximum allowed by \(p=2\) with probability \(1-o(1)\). For any bounded range of \(i/L\), at a prime \(p>B^2\) the two tests fail at width \(d=O(L)\) precisely if a deficient site occurs at some \(i<d\). Thus their widths are clipped at the same first marked offset. The Poisson zero probability on \([0,t)\) yields the exponential law of that offset divided by \(L\). Both binary widths concentrate at \(K/(2e)\) on scale \(K\). When \(\tau\) is finite this gives (3) by convergence in probability; when \(\tau=\infty\) neither binary threshold is reached on any bounded interval of the \(L\) scale. The exact survival probabilities at \(L=\lfloor K/2\rfloor\) follow by squeezing the random binary maxima between deterministic relative widths \(1\pm\epsilon\) and \(1/2\pm\epsilon\), then sending \(\epsilon\) to zero. [Small-prime and binary maxima](MovingWidth.md)

## Independence from the binary Gaussian

It suffices to add each fixed moment of the normalized centered binary digit sum to (4) in the regime (2). Take the low \(k_0=\lfloor K(1-H^{-1/2})\rfloor\) digits. A specified product of \(m\) centered digits is bounded and has an exact discrete Fourier expansion with sum of absolute coefficients \(O_m(B^m)\). Indeed one bit is a half interval on the cyclic group of order \(2^j\). The normalized nonconstant coefficients have absolute value \(O(1/\min(v,2^j-v))\) by summing their geometric series. Products multiply the coefficient bounds, including when a bit is repeated.

Approximate the prime indicator by its product of majorants. For a signed bit product the absolute error is bounded by the unweighted positive excess calculated above. In the nonconstant prime modes the added bit phases are precisely the arbitrary linear slopes already covered. In the constant prime mode, the odd step \(P\) permutes the residues modulo \(2^{k_0}\). Along the CRT progression their distribution is uniform to total variation \(O(2^{k_0}P/X)\ll X^{-1/\sqrt H+r/H}\). Consequently their expectation differs by this quantity from the expectation for \(k_0\) fair independent bits. Summing over all \(O(K^m)\) choices of bit positions still leaves an arbitrarily small inverse power of \(B\) in the absolute error by choosing \(N\) larger. Thus all mixed moments factor in the limit. Independent Gaussian and Poisson variables are jointly determined by their moments.

The centered sum of the omitted bits divided by \(\sqrt K\) tends to zero in probability. Up to bit \(\lfloor K-K^{1/3}\rfloor\) the true digits are uniform to total variation \(O(2^{-K^{1/3}})\), so the omitted centered subblock there has variance \(O(K/\sqrt H)\) in the fair model. The remaining top bits contribute deterministically \(O(K^{1/3})\). This transfers the mixed distribution to the full digit sum and, by the preceding probability bound, to genuine failing primes.

## Super-polynomial rarity for the untruncated factorials

Fix \(0<\eta<1\) and \(L\to\infty\), \(L=O(B)\). Take just the band
\[
 h=\lfloor(1-\eta)\log_2 L\rfloor,\qquad
 h+\tfrac14\ \le\ B/\log p\ \le\ h+\tfrac34 .
\]
It satisfies both trims for large \(X\), since \(B/h\gg D^6\). Set \(I=\{0,\ldots,L-1\}\) and \(Z=Z_1\). Its Poisson comparison parameter is
\[
 \mu=L\,2^{1-h}\sum_{p\ {\rm in\ band}}\frac1p
 \asymp_\eta L^\eta/\log L
\]
by the reciprocal-prime theorem. For every fixed \(s\), (4) through order \(2s\) compares the centered moment \(\mathbb E(Z-\mu)^{2s}\) with that of a Poisson variable of mean \(\mu\), with error \(o(1)\). Indeed the monomial-to-factorial conversion and centering cost at most \(O_s((1+\mu)^{2s})\), while the absolute errors in (4) can decay by any power of \(B\). The Poisson centered moment is \(O_s(1+\mu^s)\), as is seen by expanding \(\exp(\mu(e^t-1-t))\) to order \(2s\). Thus \(\Pr(Z\le\mu/2)\ll_s\mu^{-s}\). In particular, outside a proportion \(O_{\eta,A}(L^{-A})\), there are \(\gg_\eta L^\eta/\log L\) distinct genuinely deficient primes in this one band alone, by choosing \(s\) sufficiently large. Every counted prime divides exactly one window row and has zero carries there. It defeats both factorial tests regardless of its multiplicity.

This proves (1) for \(L=O(B)\). Larger feasible widths are already ruled out by \(2\). In fact \(v_2(D_L(n))\ge v_2(L!)=L-s_2(L)\ge L-\log_2(L+1)\), while either endpoint has at most \(K+2\) binary ones. Hence \(L>2K+4\) is impossible for all sufficiently large \(X\). Enlarging the constant covers bounded \(X\) and bounded \(L\). Summing the bound with \(A\) larger than the desired moment order proves uniform boundedness of the moments. These upper bounds apply at the right endpoint; for fixed width, changing to the left endpoint shifts an averaging interval by exactly that width.

