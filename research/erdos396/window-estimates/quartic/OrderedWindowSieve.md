# Sifting four consecutive factorial positions past the square root

Write \(D(n,K)\) for the reduced denominator of \((2n)!/((n+K)!)^2\), and \(\omega(D)\) for its number of distinct prime factors. If only finitely many \(m\) satisfy \(((m+4)!)^2\mid(2m)!\), every sufficiently long window, **uniformly in its starting point \(n\ge0\)**, satisfies
\[
\begin{aligned}
\#\{p\mid D(n,K):p>\sqrt K\}&\ \ge (0.00962-o(1))\sqrt K,\\
\#\{p\mid D(n,K):p>K^{0.505907}\}&\ \gg K^{0.505907},\\
\log D(n,K)&\ \ge (0.0884091-o(1))K\log K .
\end{aligned}
\]
Consequently even \(O(\sqrt K)\) distinct missing primes, along any sequence of unbounded widths, would suffice for infinitely many exact width-four starts. There is no restriction on their exponents or sizes, or on the size of \(n\). Existence of such a sequence is open. An unconditional construction gives infinitely many width-four windows missing at most one prime to the first power. The two statements concern different window lengths. [Earlier denominator theorem](SparsePrimeCorrections.md) · [One-prime construction at fixed width](OnePrimeWidthFour.md)

## Counting necessary conditions for failure

Fix the desired width \(L\), and take starts \(n\le m\le n+K-L\). Put
\[
 \Lambda(x)=L\int_0^x 2^{1-\lfloor 1/t\rfloor}\frac{dt}{t},\qquad \Lambda(0)=0 .
\]
Apart from a fraction tending to zero, a failed test at a prime \(p\le K^b\), for fixed \(b<1\), must give the following mark. There is a site \(v=m+i\), \(1\le i\le L\), divisible by \(p\). For \(h=\lfloor\log K/\log p\rfloor\) it satisfies
\[
                 \{v/p^j\}<1/2\qquad(2\le j\le h).
\]
A prime can mark at most one site for \(p>L\). Only these displayed digits are tested. Thus absence of the marks gives a lower bound on the fraction passing the factorial tests.

Here are details of the uniformity. For a fixed prime the failing fraction tends uniformly to zero by the complete-block carry argument. For \(p>P>2L\) the proportion of repeated factors \(p^2\mid m+i\), summed over \(p\le K^b\), is \(O_L(\sum_{p>P}p^{-2}+\pi(K^b)/K)\). At every other failure the central-binomial recurrence makes the doubled factorial test equivalent to \(p\mid v,\ p\nmid\binom{2v}{v}\). Kummer's carry formula gives the displayed marks. First restrict to \(p>K^\epsilon\). For the omitted primes, band \(h\) contributes \(O_L((2/3)^{h-1})\) to the simple-mark density: \(p^h\le K\), complete blocks cost a factor at most two, the zero units digit has probability \(1/p\), the other marked digits have conditional proportion at most \(((p+1)/(2p))^{h-1}\), and each band's prime harmonic mass is bounded. Letting \(P\to\infty\) and \(\epsilon\downarrow0\) removes the two errors uniformly. [Complete-block proof and subwindow divisibility](SparsePrimeCorrections.md)

On compact exponent boxes inside single bands, mixed incidences of distinct marked primes with exponents \(\alpha_i=\log p_i/\log K\) have limiting measure \(\prod_i d\Lambda(\alpha_i)\) whenever \(\sum_i\alpha_i<1\). This holds for arbitrary translates. In the joint digit theorem the CRT progression has length \(K/\prod_i p_i+O(1)\); translating its start or changing the individual sites affects only the initial phase of each geometric sum. All bounds on those sums use the modulus of their common ratio and the length. The modulus, the complete-block estimates, and the zero-frequency discrepancy are independent of the translate. Each choice of sites contributes the product of the corresponding digit-box volumes, and summing the sites supplies one factor \(L\) per prime. A boundary strip inside \(\sum\alpha_i\le1\) costs at most twice its prime harmonic mass per site tuple, since \(K/\prod p_i\ge1\). Mertens' theorem makes that mass vanish as the strip shrinks. This justifies integration over the piecewise linear regions below. The arithmetic input and its derivative estimate are given in full in the joint digit proof. [Joint digit theorem](../moments/WindowMoments.md) · [Arias de Reyna's derivative estimate](https://arxiv.org/abs/2407.02094)

## The ordered sieve

Fix \(0<b<1\). Write \(E_p\in\{0,1\}\) for the marks from \(K^\epsilon<p\le K^b\). On any start, count the nonevent by the exact identity
\[
  1_{\sum E_p=0}
   =1-\sum_p E_p+\sum_{p>q}E_pE_q\prod_{r<q}(1-E_r).
\]
If there are \(u\) marks, the double sum counts all \(u-1\) ordered pairs with the smallest mark as second member when \(u\ge1\). Every summand is nonnegative. Retain the pairs with \(\alpha_p+2\alpha_q<1\); on them minorize the product by \(1-\sum_{r<q}E_r\). The pair moments and all subtracted triple moments have exponent sum below one. Remove \(\epsilon\) as above. With
\[
 c(a)=\min\{a,(1-a)/2\},\quad J(v)=v-v^2/2,
\]
the lower limiting fraction passing every prime \(p\le K^b\) is at least
\[
          F_L(b)=1-\Lambda(b)+\int_0^b J(\Lambda(c(a)))\,d\Lambda(a).       \tag{1}
\]
Indeed the retained ordered pairs with largest exponent \(a\) contribute \(\Lambda(c(a))\), while the triples with middle exponent below \(c(a)\) contribute \(\Lambda(c(a))^2/2\). At general \(L\) one may further restrict the middle exponent to \(\Lambda^{-1}(1)\) whenever this value is attained, ensuring a nonnegative correction. No joint law at product above \(K\) was used. Lean verifies the underlying finite inequality for an arbitrary selection of pairs, with the pinned Erdős 727 import. [Finite Lean proof](OrderedWindow.lean)

At width four \(\Lambda(1/3)<1\), so no further restriction is needed. Rational lower sums for (1) give

| \(b\) | Certified lower fraction |
| --- | ---: |
| \(1/2\) | \(0.0385046\) |
| \(101/200=0.505\) | \(0.0055097\) |
| \(2023/4000=0.50575\) | \(0.0005746\) |

The certificate uses \(1/4000\) steps and rational enclosures for the logarithms in each band. On a cell \([l,r]\), \(c(a)\ge\min(c(l),c(r))\), and \(J\) is increasing on the range used. These give lower sums even across a digit-band boundary. [Exact replay](ordered_window_sieve.py)

## An improvement from four and five simultaneous marks

At width four, omit exponents below \(1/65\) and let \(\lambda\) be the remaining cumulative measure. The total possible loss in actual small-prime failures is bounded in the limit by \(\tau=8/(65\cdot2^{64})\), using the one-prime bound and \(\log(1+1/h)\le1/h\). For each retained pair in the proof of (1), apply the same ordered identity to its remaining smaller primes. This produces positive quadruple terms with last exponent \(s\). Retain a quadruple with descending exponents \(a,q,r,s\) only when \(a+q+r+2s<1\). Subtracting all fifth terms with last exponent below \(s\) now stays inside the product range. Integrating \(s\) and its fifth correction together gives the following additional term in (1), with \(\Lambda\) replaced by \(\lambda\):
\[
 \int_{a\le b}\int_{q<c(a)}\int_{r<q}
 J\!\left(\lambda\!\left(\min\{r,(1-a-q-r)/2\}\right)\right)
                                d\lambda(r)\,d\lambda(q)\,d\lambda(a).
\]
Subtract \(\tau\) once at the end. All arguments of \(J\) are in \([0,1/2]\) here.

At \(b=505907/10^6\), the first three terms exceed \(-0.000218800285\), and the extra term exceeds \(0.000221381895\). The entire lower bound exceeds **\(0.00000258161\)**, uniformly in the translate. For the first integral, the portion up to \(1/3\) equals \(\lambda(1/3)^2/2-\lambda(1/3)^3/6\). On each of \([1/3,1/2]\) and \([1/2,b]\) the integrand with respect to \(da\) is \(kJ(\lambda((1-a)/2))/a\), with \(k=2,4\) respectively. Its second derivative has magnitude below 500, using \(a\ge1/3\), \(1-a>.49\), and the first two derivative bounds \(1/(1-a)\) and \(1/(1-a)^2\) for the inner mass. The replay subtracts the composite midpoint error. For the positive term it uses rational lower rectangles on a \(1/12000\) grid, requiring distinct bins and checking the cutoff at their upper ends. Each grid weight and the monotone inner \(J\) is rounded down. A fourth power of the grid size is avoided by summing the two innermost variables as a function of the remaining exponent budget. [Fifth-order certificate](five_prime_window.py)

## Passing from a prime cutoff to the full factorial statement

Every missing prime at a subwindow divides \(D(n,K)\). If only finitely many starts are exact at width \(L\), all but \(O_L(1)\) of the starts surviving (1) must have some missing prime \(p>K^b\). Each such prime hits at most \(L(K^{1-b}+1)\) starts. Whenever \(F_L(b)>0\) this proves
\[
 \#\{p\mid D(n,K):p>K^b\}\ \ge\ (F_L(b)/L-o(1))K^b .
\]
For width four, if \(\omega(D(n,K))\le K^{0.505+o(1)}\) along an unbounded sequence, use \(b=0.50575\). At most \(o(K)\) starts passing this cutoff fail later. In particular at least \(0.0005746-o(1)\) of the starts are exact on this sequence.

For the size estimate, group all starts by their residues modulo \(L\). The subwindows in each group have disjoint interiors, and their reduced denominator product divides \(D(n,K)\). Thus \(\sum_m\log D(m,L)\le L\log D(n,K)\). Under the finiteness assumption the lower limiting fraction with \(\log D(m,L)>b\log K\) is at least \(\max(F_L(b),0)\). Integrating in \(b\) and applying Fatou's lemma on an arbitrary sequence of starts gives a uniform lower coefficient \(\frac1L\int_0^1\max(F_L(b),0)\,db\). The cutoff probability estimate can be restricted to any shorter interval of integration as well. For width four the script certifies \(0.0884091\) by right-endpoint lower sums, since (1) decreases. This also strengthens the congruence restriction on any ordinary width-\(W\) endpoint under the same assumption: the \(e^{O(W)}\) classes in the earlier covering have moduli at least \(\exp((0.04420455-o(1))W\log W)\). [Ordinary-witness covering](CollisionDenominators.md)

## Other fixed widths

For integer \(h\ge1\), restrict the marks to \(K^\epsilon<p\le K^{1/h}\). All factorial moments through degree \(h\) converge uniformly in the translating point to those of a Poisson law of the trimmed mean. Removing upper boundary strips is legitimate by the product estimate. For the tiny primes use only the first-moment tail when passing from the zero event to the full factorial test; no high moment of actual unbounded translates is needed.

In particular, if \(\Lambda(1/h)<\lfloor(h+1)/2\rfloor\), a positive fraction of starts pass every prime through \(K^{1/h}\), uniformly in \(n\). Apply the earlier Charlier minorant of degree \(2s-1\), \(s=\lfloor(h+1)/2\rfloor\), for the untrimmed Poisson mean. Its expectation is strictly positive and varies continuously with the trimmed mean, so the tiny-prime loss tends to zero. Thus finiteness at width \(L\) forces \(\gg_{L,h} K^{1/h}\) distinct larger primes in every long denominator. As \(L\) grows, one may take \(h=\log_2 L-2\log_2\log L+O(1)\), rounding upward with a sufficiently large constant, because \(\Lambda(1/h)\sim4L/(h2^h)\). The short-width and \(h\) are fixed before \(K\to\infty\). The contribution here is the uniform translated factorial test and the ensuing restriction on every reduced denominator. [Earlier Charlier polynomial and exact finite positivity criterion](../moments/CriticalWindow.md)
