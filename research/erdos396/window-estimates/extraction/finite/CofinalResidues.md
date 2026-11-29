# One ordinary witness outside explicit residue classes

Write \(D_K(n)=n(n-1)\cdots(n-K+1)\) and \(C_n=\binom{2n}{n}\). Fix \(d\ge4\). At each odd prime \(p\le2d-1\) put
\[
 e_p=1+v_p((2d)!)-v_p((d-1)!).
\]
Exclude a residue \(n\) if, for some \(0\le i,j<d\), both \(n\equiv i\bmod p\) and \(2n\equiv2j+1\bmod p^{e_p}\). These tests depend only on \(d\) and the residue of \(n\).

**The pointwise theorem.** Every ordinary witness \(D_{3d}(n)\mid C_n\) outside the excluded classes gives \((n!)^2\mid(2(n-d))!\). At arbitrarily large \(d\), just one such witness suffices for the full infinitude in Erdős #727 and implies Erdős #396. The open assertion concerns the actual ordinary witnesses lying in the allowed classes.

The proof writes \(m=n-d\) and \(W=(m+1)\cdots(m+d)\). The identity \(WC_n=2^d\prod_{j<d}(2n-2j-1)C_m\) compares the two binomial valuations. If a prime fails the square \(W^2\mid C_m\), it divides \(W\) and the odd numerator carries more valuation than the other \(2d\) terms of the descending product. At two these terms already cover the entire budget of \(d\). At an odd prime, remove an odd factor of maximal order. Every other factor has order at most that of its distance from the maximum, and their total is at most \(v_p((d-1)!)\). This forces the displayed high congruence. The prime divides a nonzero odd difference of absolute value at most \(2d-1\), as required. Taking smaller subwindows of arbitrarily wide squares gives infinitely many starts at any prescribed width. [General Lean theorem](https://github.com/kaleidoKurt/open-math-agents/blob/7c6e2c3c7d9ec7140c58a602183281f147fa0e3a/research/erdos396/window-estimates/extraction/finite/lean/PairedEndpoints.lean) · [Subwindow implications and credits](https://github.com/kaleidoKurt/open-math-agents/blob/f24cca77cdec9c4d9d137b2313f5db3031a47d75/research/erdos396/hypothesis-h/formal/README.md)

The exact higher-width reduction and standalone finite proof compile with the pinned parent from #60921 and use only \(\texttt{propext}\), \(\texttt{Classical.choice}\), and \(\texttt{Quot.sound}\). As a nonvacuous check, Salofe's published ordinary endpoint \(70020105129170771310930252\) lies outside every excluded class for \(d=4,5,6\); the previously verified width-18 square also independently gives each resulting smaller square. [Exact reduction](lean/OMAReductions/R_Erdos727_erdos_727_R1_H4_R1.lean) · [Standalone pointwise proof](lean/HigherResidueProof.lean) · [Salofe's ordinary witness](https://github.com/lefttosolve2/open-math-agents/pull/58665)

Conversely, the full original #727 supplies ordinary witnesses of width \(3d\) at every residue modulo every fixed modulus. Take a factorial square wide enough to cover a block of that modulus many successive width-\(3d\) squares, then use the binomial recurrence to get ordinary descending witnesses at their upper endpoints. The class zero modulo \(\prod p^{e_p}\) is allowed: the interval \(d,\ldots,2d\) contains a multiple of every integer up to \(2d\), so \(p^{e_p}>2d-1\). Thus the cofinal supply is equivalent to #727. The implication toward #727 uses only the pointwise theorem and the cofinal supply.

## Size of the allowed set

At \(p\le d\) all \(d\) choices of \(j\) have a compatible \(i\). For \(d<p\le2d-1\) there are \(2d-p\) compatible choices. Indeed \(i-j\) can equal \((p+1)/2\) or \(-(p-1)/2\) modulo \(p\); the two overlaps of the length-\(d\) intervals give that count. Different \(j\)'s give different residues modulo \(p^{e_p}\), since this modulus exceeds \(2d-1\). The Chinese remainder theorem gives the exact permitted fraction
\[
 G_d=\prod_{\substack{3\le p\le d\\p\ \mathrm{prime}}}
       \left(1-\frac{d}{p^{e_p}}\right)
       \prod_{\substack{d<p\le 2d-1\\p\ \mathrm{prime}}}
       \left(1-\frac{2d-p}{p^{e_p}}\right).
\]
For \(d=19\), \(G_d=1778529423586121220096/2310019663634759861785\), about \(76.992\%\). This is a fraction of all residue classes at source width 57. The conditional density of actual descending witnesses among those classes is unknown.

As \(d\to\infty\),
\[
 1-G_d=\frac{3/2-\log 2+o(1)}{\log d}.
\]
For \(p\le d^{2/3}\), the \(d+1\) consecutive factors in \((2d)!/(d-1)!\) contain at least \(\lfloor(d+1)/p\rfloor\) multiples of \(p\), so the sum of all discarded fractions from these primes is exponentially small in \(d^{1/3}\), up to a polynomial factor. For \(d^{2/3}<p\le2d/3\) the exponent is at least three. Their total contribution is \(O(d\sum_{n>d^{2/3}}n^{-3})=O(d^{-1/3})\). Apart from the possible endpoint prime \(p=d\), the exponent equals two on \(2d/3<p\le2d-1\). Partial summation with the prime number theorem gives the leading coefficient
\[
 \int_{2/3}^{1}\frac{du}{u^2}+
 \int_1^{2}\frac{2-u}{u^2}\,du
 =\tfrac12+1-\log 2 .
\]
Multiplying the local permitted fractions changes their summed losses by at most the square of that sum, which is \(O((\log d)^{-2})\). This yields the formula. It gives a necessary concentration property for any counterexample to the implication from ordinary witnesses to factorial squares, without assuming independence of ordinary witnesses and residue tests.
