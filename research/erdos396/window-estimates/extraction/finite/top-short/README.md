# Short arithmetic progressions for top-site extraction

Let \(C(n)=\binom{2n}{n}\) and \(D_M(n)=\prod_{i=0}^{M-1}(n-i)\). An exceptional index of the progression \(n=a+dt\), \(0\le t<H,\ d>0\), satisfies \(M\le n,\ D_M(n)\mid C(n)\) and has \(n-j\nmid C(n-j)\) for some \(0\le j<L\). Assume the top offsets are safe, meaning
\[
  \kappa_p(j):=v_p C(j)\le A_p(M,j):=v_p(j!)+v_p((M-1-j)!)
\]
for every \(p,j\). This holds for \(M\ge L+P(2L-2)\), where \(P(y)\) is the largest prime at most \(y\), for \(L\ge2\). In particular take \(M\ge18\) for \(L=7\) and \(M\ge50\) for \(L=19\). [Proof of the width threshold](../SharpLocalThreshold.md)

| Number of distinct odd primes at most \(2L-3\) dividing the step | Length sufficient for \(L=7\) | Length sufficient for \(L=19\) |
|---|---:|---:|
| 0 | 14 | 107 |
| At most 1 | 31 | 224 |
| At most 2 | 90 | 1,167 |
| At most 3 | 225 | 3,620 |
| Unrestricted | 482 | 214,095 |

In an all-descending progression of each stated length there is an endpoint whose top \(L\) sites all divide their own central binomial coefficients. Each length works for every height. Partitioning a longer progression into \(H\)-term pieces supplies at least one such endpoint in each full piece, potentially at different positions. A full congruence class of good indices is a separate stronger conclusion of the product-modulus construction. The table contains sufficient lengths. Their optimality as arithmetic statements is open. [Exact integer certificate](./top_short.py) · [Independent Legendre and residue checks](./cross_check.py)

## A uniform quasipolynomial length

Put \(B=2L+1,\ c=\lceil\log_2 B\rceil\). For every positive \(L\), a length
\[
 H\ge B^{4c}
\]
suffices. The case \(L=1\) also follows immediately from the endpoint condition. In fact the proportion of exceptional indices tends uniformly to zero as \(L\to\infty\) already for \(H\ge B^{\log_2 B}\).

To prove these assertions, suppose \(x=n-j\) fails at \(p\), and write \(p^e\Vert x\). The other window terms form consecutive blocks of lengths \(j,M-1-j\), whose products are multiples of the corresponding factorials. Hence \(\kappa_p(n)\ge e+A_p(M,j)\). For \(p=2\), binary digit-sum subadditivity gives \(\kappa_2(n)\le\kappa_2(x)+\kappa_2(j)\), excluding any failure. At odd \(p\), if \(p^e>2j\), doubling \(x+j\) separates its two digit blocks to give \(\kappa_p(n)=\kappa_p(x)+\kappa_p(j)\), also excluding failure. Consequently every exceptional pair has odd \(p\), \(1\le e\le\lfloor\log_p(2j-1)\rfloor\), and \(\kappa_p(x)<e\).

Write \(d=p^v u,\ p\nmid u\). The \(m=\lfloor\log_p H\rfloor\) digits of \(x\) at positions \(v,\ldots,v+m-1\) run through all \(p^m\) words in each complete block of that many indices. The incomplete block at most doubles the fraction of any admissible word set. This follows by dividing \(a-j+dt\) by \(p^v\) and reducing the quotient modulo \(p^m\).

For \(p>\sqrt B\) a failure requires \(e=1\), so every digit in this block is at most \((p-1)/2\). Its complete-word fraction is at most \((2/3)^{4c}<2^{-2c}\). For \(p\le\sqrt B\) we have \(m\ge8c\) and \(e\le(2/3)c\), since \(p\ge3\). In a uniformly random word let \(X\) count digits at least \((p+1)/2\). Every such digit forces a carry. Their fraction per digit is at least \(1/3\), so
\[
 \Pr(X<e)\le5^e\mathbb E(5^{-X})
 \le[5^{2/3}(11/15)^8]^c<2^{-2c}.
\]
The last inequality is the integer comparison \(4^3 5^2 11^{24}<15^{24}\). There are fewer than \(B^2/2\) pairs, so even including the incomplete-block factor their union occupies less than \(H\).

For the asymptotic assertion one can take \(H_0=\lceil B^{\log_2 B}\rceil\). The following estimates are uniform for \(H\in[H_0,2H_0]\). Decompose any larger \(H\) into blocks whose lengths lie in this interval. Put \(z=\log B,\ \eta=z^{-1/2},\ \delta=1/32\). For \(p\le B^\delta\) the same expectation at \(1/2\) bounds the complete-word fraction by \(2^e(5/6)^m\), where \(2^e\le B^{2/3}\) and \(m\ge z/(\delta\log 2)-1\). Summing over all \(O(B^2)\) pairs gives \(o(1)\).

For \(p\ge B^\delta\) the allowed number of carries is bounded by a constant depending only on \(\delta\). If \(p\mid d\), only \(L/p+1\) offsets at most satisfy \(p\mid x\). If \(p\nmid d\), process each offset on the single index class for which \(p\mid x\). This class has at most \(H/p+1\) indices and is a unit-step progression in \(x/p\) with step coprime to \(p\). Bounding its bad words saves the factor \(1/p+1/H\). Over \(B^\delta\le p\le B^{1-\eta}\), each eligible pair has, on the relevant class, at least \(z/((1-\eta)\log 2)-O(1)\) complete digit positions. The proportion of words with at most \(O_\delta(1)\) upper-half digits is bounded by \(O_\delta((1+z)^{O_\delta(1)}((p+1)/(2p))^m)\), which is \(O(B^{-1}e^{-c_0\sqrt z})\) for some \(c_0>0\). The eligible weights sum to \(O(B\log\log B)\), giving \(o(1)\). On \(B^{1-\eta}<p\le B\), zero carries are required and the conditional word fraction is \(O(1/B)\). Mertens' formula gives \(\sum_{B^{1-\eta}<p\le B}1/p=o(1)\), and \(\pi(B)=o(B)\). Thus this band's eligible weights sum to \(o(B)\) as well.

## Finite certificate

For an odd prime and \(x=n-j\) with \(\kappa_p(x)<e\), the gain \(\kappa_p(n)-\kappa_p(x)\) is at least \(g=1+A_p(M,j)\). The central-binomial recurrence expresses it as
\[
  \sum_{s=1}^j\{v_p(2(x+s)-1)-v_p(x+s)\}.
\]
At every power \(p^h\) the numerator and denominator counts differ by at most one, as both run through \(j\) consecutive residues up to multiplication by a unit. Above the highest valuation of an odd numerator the difference is nonpositive. Therefore for at least one \(s\in[1,j]\) we have \(p^g\mid2(n-j+s)-1\). As \(p\mid x\), the possible \(s\) start at \((p+1)/2\) and advance by \(p\).

For each prime the program chooses a lower-digit modulus \(q=p^k>2L-3\) and tests the residues \(r=n\bmod q\) against that necessary congruence through precision \(\min(g,k)\). For \(y=(r-j)\bmod q\) the case \(y=0\) cannot fail, since the true valuation then exceeds its proved bound. For other \(y\) the code computes \(e=v_p(y)\), requires \(p^e\le2j-1\), and keeps the positive threshold \(w=e-\kappa_p(y)\). Fixing this residue, any failure requires fewer than \(w\) carries in the varying upper word. If the low block sends an incoming carry, ignoring it can only enlarge the upper bound.

For \(v=v_p(d)<k\), the indices attaining each compatible \(r\) form a class modulo \(p^{k-v}\). The quotient above the fixed \(k\) digits varies with step \(d/p^v\) on that class, a unit. Across different offsets the upper quotients differ only by the borrow at \(r<j\). Thus the largest threshold in each of the two borrow groups suffices. For \(v\ge k\), the residue \(r\) is fixed and the varying upper word starts above digit \(v-1\). Ignoring the middle \(v-k\) digits remains valid. Within each of the same two groups the upper quotient is again common. If \(n\bmod p^v\ne r\) then \(n\bmod p^v\ge q\ge L\), and no offset borrows. Therefore the calculation for \(v=k\) is also a bound for every \(v>k\), and any spurious group split only increases the sum.

For \(H'\) terms of a unit-step progression in the upper word, let \(U(H',c,w)\) bound the number having fewer than \(w\) carries with incoming carry \(c\in\{0,1\}\). The base values are zero for \(H'=0\) or \(w\le0\), and one for \(H'=1,w>0\). Partition by the units digit. Each digit occurs \(\lfloor H'/p\rfloor\) or \(\lceil H'/p\rceil\) times, and the resulting upper progression has unit step again. Exactly \((p+1)/2-c\) digits output zero carry and retain \(w\). The others output one carry and use \(w-1\). Assign the \(H'\bmod p\) longer classes to the largest increases between the two candidate lengths. This bounds every possible starting phase and unit step and gives the integer recursion in the verifier. The identical longer-class calculation is used over the compatible low residues for \(v<k\).

The program minimizes among valid \(k\) for each fixed \(v\), maximizes over the possible residues of the initial term, and sums the independent prime upper bounds. The maximum tested \(p^k\) is 40,000. Larger precisions are unnecessary for these certificates. To certify restricted steps, start with the limits for \(v=0\) and add the largest possible excesses for the permitted number of prime divisors. The verifier recomputes each displayed length with at most \(H-1\) exceptional indices. Its companion independently enumerates all low-residue profiles at the first precision and checks 296 progressions by exact factorial valuations. Both scripts use the Python standard library. [Certificate](./top_short.py) · [Cross-check](./cross_check.py)
