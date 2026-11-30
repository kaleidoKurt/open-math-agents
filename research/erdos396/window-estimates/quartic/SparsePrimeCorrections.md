# Long factorial windows with few distinct missing primes

Erdős 727 is equivalent to the existence of arbitrarily wide factorial windows whose reduced denominator involves a subpower number of distinct primes. The sizes of those primes, their exponents, and the absolute height of the window are unrestricted.

More precisely, let \(D(n,K)\) be the positive reduced denominator of \((2n)!/((n+K)!)^2\), and let \(\omega(b)\) count distinct prime divisors, with \(\omega(1)=0\). Suppose \(K\to\infty\) along any sequence and \(n=n_K\ge0\). Put
\[
 \beta=\limsup_{K\to\infty}\frac{\log(2+\omega(D(n,K)))}{\log K},
 \qquad
 T(b)=\int_0^b 2^{1-\lfloor1/x\rfloor}\,\frac{dx}{x},\quad T(0)=0.
\]
If \(\beta<1\), then for each fixed \(L\ge1\),
\[
 \liminf\frac1K
  \#\{n\le m\le n+K-L: ((m+L)!)^2\mid(2m)!\}
                  \ \ge\ 1-LT(\beta).                                      \tag{1}
\]
Thus \(\beta=0\) suffices for density one among these starts at every fixed width. Conversely the original assertion supplies windows with \(D(n,K)=1\) for arbitrarily large \(K\).

A counterexample even at width four would therefore force **every sufficiently long window** to have \(\omega(D(n,K))\ge K^{0.43249327}\), uniformly in its starting point. Equivalently, an infinite sequence beating that bound would prove width four. More generally the number \(0.43249327\) may be replaced by any fixed exponent below the root of \(4T(b)=1\). The independent one-prime result establishes \(\omega(D)\le1\), and even squarefree \(D\), infinitely often at the single width four. The new equivalence requires growing widths. [Width-four result](OnePrimeWidthFour.md) · [Exact threshold check](sparse_prime_corrections.py)

## Products of denominators on disjoint windows

For all nonnegative \(n,k,l\),
\[
                  D(n,k)D(n+k,l)\ \mid\ D(n,k+l).                           \tag{2}
\]
In particular, the denominator of each subwindow divides that of the whole window. For a prime \(p\), put \(A(x)=v_p((x!)^2)\) and \(B(x)=v_p((2x)!)\). Both are nondecreasing, and \(A(x)\le B(x)\) by integrality of the central binomial coefficient. The valuation of \(D(a,b-a)\) is the number of integers in \((B(a),A(b)]\). For two adjoining subwindows these sets are disjoint and both lie in \((B(n),A(n+k+l)]\). This proves (2), including when an interval is empty.

Induction gives the product divisibility for any partition, with arbitrarily many subwindows. It already shows that if only finitely many width-\(L\) starts succeed, then all width-\(K\) denominators have at least \(\lfloor K/L\rfloor-O_L(1)\) prime factors counted with multiplicity. Indeed, partition into disjoint length-\(L\) windows and discard the bounded number that succeed and the short final part. Estimate (1) counts **distinct** primes instead. The Lean file checks (2), the equal-length partition, subwindow divisibility, and the equivalence between denominator one and the original factorial divisibility. [Lean proof](WindowDenominators.lean)

The same Lean file proves the equivalence to the exact pinned statement of Erdős 727 when every correction is a single prime to the first power. Two adjacent width-\(L\) subwindows then have denominator product dividing a prime, so one is exact. A sufficiently wide corrected window contains such a pair beyond any prescribed starting bound. Conversely an exact window at each width already supplies a corrected one. The larger support and size criteria below are conventional proofs. [Kernel-checked equivalence](WindowDenominators.lean)

## Uniform estimate in a translated interval

Fix \(0<b<1\). For arbitrary \(n\ge0\), at most
\[
                     (L T(b)+o_L(1))K                                       \tag{3}
\]
starts \(m\in[n,n+K-L]\) fail a width-\(L\) valuation at a prime \(p\le K^b\). The error tends to zero for fixed \(L,b\), uniformly in \(n\), even if \(n\) grows faster than any prescribed function of \(K\).

Write \(C_m=\binom{2m}{m}\). The test at \(p\) is \(2v_p\big(\prod_{i=1}^L(m+i)\big)\le v_p C_m\). For each fixed prime, bound the fraction of starts with some \(p^A\mid m+i\) by \(L(p^{-A}+O(1/K))\). Otherwise at most \(2LA\) carries are needed. Within a complete residue block modulo \(p^h\) the lowest \(h\) digits of \(m\) are independent and uniform. Every digit strictly greater than \((p-1)/2\) supplies a carry when doubling \(m\). For fixed \(p,A\) the probability of fewer than \(2LA\) such digits tends to zero as \(h\to\infty\). A partial block costs at most \(O(p^h/K)\) after counting full blocks. First let \(K\to\infty\), then \(h\to\infty\), then \(A\to\infty\). This proves the fixed-prime assertion uniformly in the starting point.

Now fix \(P>2L\). The incidence of \(p^2\mid m+i\) for \(P<p\le K^b\) is at most
\[
            L\sum_{p>P}p^{-2}+O_L(\pi(K^b)/K)
\]
as a fraction of starts. Outside these repeated factors, any failure requires a unique \(q=m+i\) divisible by \(p\) and \(v_p(C_q)=0\). Indeed, in the recurrence for \(C_{m+i}/C_m\) the denominator has just the multiple \(q\), and all of \(2m+1,2m+3,\ldots,2m+2i-1\) are nonzero modulo \(p>2L\).

Fix a band \(K^{1/(h+1)}<p\le K^{1/h}\). Conditional on \(p\mid q\), absence of any carry forces each of the next \(h-1\) digits of \(q\) to be at most \((p-1)/2\). In one complete block modulo \(p^h\) the number of such residues is at most \(((p+1)/2)^{h-1}\). In the part of the band with \(h+\varepsilon\le\log K/\log p\le h+1-\varepsilon\), the end blocks therefore cost \(o(K/p)\) per prime, uniformly in \(n\). Each site contributes at most \((2^{1-h}+o(1))K/p\). For \(h=1\) this is the bound from mere divisibility by \(p\).

For a fixed finite list of bands the excluded boundaries contribute \(O_{L,h_{\max}}(\varepsilon)+o(1)\) in normalized incidence by the prime harmonic estimate and the elementary bound \(K/p+1\). This also handles the band containing the fixed cutoff \(b\). In the remaining small-prime tail \(h\ge H\), use the full-block bound with \(p^h\le K\). The contribution per prime and site is at most \(2(2/3)^{h-1}/p\) after normalization. The sum of \(1/p\) on any such band is bounded by an absolute constant, since its upper endpoint is at most the square of its lower endpoint. The tail tends to zero with \(H\). On a fixed exponent interval \([u,v]\) the prime harmonic mass tends to \(\log(v/u)\) by Mertens' theorem. Combining the bands, letting the strips shrink and then \(P,H\to\infty\), proves (3). This uses only complete residue blocks and the lower digits, so there is no hypothesis on the distribution of \(n\) or the upper digits. [Related complete-block estimate on a polynomial progression](MovingCubicRoots.md)

The error in (3) can also be bounded by \(O_L(K/\log K)\) in the count, uniformly for \(b\) in any fixed compact subinterval of \((0,1)\). Here are the details needed for the endpoint exponent below. For \(p\le(\log K)^2\) take \(h=\lfloor\log K/\log p\rfloor\). Outside the event that some \(m+i\) is divisible by \(p^{\lfloor h/(12L)\rfloor}\), at most \(h/6\) carries suffice. The exceptional fraction is \(O_L(p^{-\lfloor h/(12L)\rfloor}+1/K)\). In the lowest \(h\) digits the expected number strictly above \((p-1)/2\) is at least \(h/3\); the binomial tail for at most \(h/6\) is exponentially small in \(h\). In an arbitrary interval of length \(K\) the complete-block estimate multiplies this probability by at most two. Here \(h\gg\log K/\log\log K\), so summing these errors over \(p\le(\log K)^2\) costs \(o_L(1/\log K)\).

For larger primes a repeated factor costs \(O_L((\log K)^{-2}+\pi(K)/K)\) in total. The block count at a simple hit, per site and prime, is at most
\[
       {1\over p}\left({p+1\over2p}\right)^{h-1}
                        (1+p^h/K).
\]
Since \(p>(\log K)^2\) and \(h\le\log K/\log 2\), replacing the digit factor by \(2^{1-h}\) costs a relative \(O(1/\log K)\) on its bounded integrated main term. The end-block error in each band sums to \(O(h(2/3)^{h-1}/\log K)\): use \(p^{h-1}/K\le K^{-1/h}\) and \(\pi(K^{1/h})\ll hK^{1/h}/\log K\). Mertens' estimate with error \(O(1/\log x)\) costs \(O((h+1)2^{1-h}/\log K)\) per band, including partial bands. These errors are summable. This sharper version avoids trimming band edges.

## The remaining primes and the parent

Take \(\beta<b<1\). A failed subwindow has a prime \(p\mid D(n,K)\) by (2). For a particular such \(p>K^b\), failure requires some \(p\mid m+i\); otherwise \(C_m\) alone covers this prime. This accounts for at most \(L(K/p+1)\) starts. Summing over \(\omega(D(n,K))\le K^{\beta+o(1)}\) primes gives \(o(K)\) further failed starts. Combining with (3) and sending \(b\downarrow\beta\) proves (1). The lower bound yields infinitely many distinct starts whenever it is positive, even if the intervals overlap.

For \(1/3\le b\le1/2\),
\[
       T(b)=S_3+\tfrac12\log(3b),\qquad
       S_j=\sum_{h\ge j}2^{1-h}\log(1+1/h).
\]

In fact write \(\beta_L\in(0,1)\) for the unique root of \(LT(\beta_L)=1\), for \(L\ge2\). If there are only finitely many exact width-\(L\) starts, every long window has
\[
 \#\{p\mid D(n,K):p>c_L K^{\beta_L}\}
       \gg_L K^{\beta_L}/\log K,\qquad
 \log\operatorname{rad}D(n,K)\gg_L K^{\beta_L}.
\]
Take \(b=\beta_L-A/\log K\) in the \(O_L(1/\log K)\) version of (3). The one-sided slope of \(T\) at \(\beta_L\) is strictly positive. With a sufficiently large fixed \(A\), at least a constant times \(K/\log K\) starts pass all \(p\le K^b\) and fail later. Each prime \(p>K^b=e^{-A}K^{\beta_L}\) can account for at most \(L(K^{1-b}+1)\) of them. The globally bounded number of exact starts changes the count by \(O(1)\). This proves the two bounds.

The equation \(4T(b)=1\) has its unique root between \(0.43249327\) and \(0.43249328\). If arbitrarily large widths admitted a denominator with fewer than \(K^{0.43249327}\) distinct prime divisors, (1) would give infinitely many width-four starts. The script certifies both strict inequalities with rational bounds on logarithms and tests (2) directly on integer factorials. [Exact replay](sparse_prime_corrections.py)

## A criterion using the size of the denominator

There is a second equivalent route to the original conjecture. It suffices to find cofinal windows with \(\log D(n,K)=o(K\log K)\), even if the prime support is large. On any such sequence the proportion of exact subwindows tends to one at every fixed width.

Group every width-\(L\) start by its residue modulo \(L\). Within each group the subwindows are disjoint, so (2) gives
\[
                  \prod_{m=n}^{n+K-L} D(m,L)\ \mid\ D(n,K)^L .
\]
For fixed \(x>0\), a failed subwindow that passes all primes through \(K^x\) has \(\log D(m,L)\ge x\log K\). Thus its fraction is at most \(L\log D(n,K)/(xK\log K)\). Add (3), and send \(x\downarrow0\), to obtain the stated density-one criterion.

If there are only finitely many exact width-\(L\) starts, the same packing argument gives a stronger necessary size:
\[
 \liminf_{K\to\infty}\inf_{n\ge0}\frac{\log D(n,K)}{K\log K}
 \ \ge\ {1\over L}\int_0^{\beta_L}(1-LT(x))\,dx
 \ =\ \int_0^{\beta_L}2^{1-\lfloor1/u\rfloor}\,du .
\]
Indeed, at least \((1-LT(x)-o(1))K\) starts have a missing prime \(>K^x\). Integrating this tail gives a lower bound for the sum of the local logarithms by the layer-cake identity and Fatou's lemma. The equality follows by integration by parts, using \(T(\beta_L)=1/L\). At width four the coefficient exceeds \(0.07995227\). This is a statement about the reduced denominator; common factors of the two factorials have already canceled. [Rational constant check](sparse_prime_corrections.py)

There is a corresponding weakening of the open supply condition in our higher-width reduction. For an ordinary endpoint \(N\) with \(N(N-1)\cdots(N-3K+1)\mid C_N\), the proved pointwise residue theorem places every prime of \(D(N-K,K)\) among its explicit odd-prime collisions \(p\le2K-1\). Hence it suffices, at cofinal \(K\), to find one such endpoint for which the **number of distinct collision primes** is \(K^{o(1)}\). The preceding argument produces full squares from that supply with no restriction on collision depths. The reverse implication follows from the residue-free supply furnished by arbitrarily wide full squares. Existence of the cofinal supply remains the missing step. [Pointwise residue theorem and argument](https://github.com/kaleidoKurt/open-math-agents/blob/43deaf56981216667ccce4224d118835006a6831/research/erdos396/window-estimates/extraction/finite/CofinalResidues.md) · [Official higher-width reduction](https://github.com/lefttosolve2/open-math-agents/pull/111673)
