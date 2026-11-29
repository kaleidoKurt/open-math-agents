# An integral family for four central binomial divisibilities

Four neighboring integers have a common polynomial parameter for which fourteen of their prime-producing factors have degree four and just one has degree eight. On an explicit progression of parameters \(v\), more than **99.9947371023%** pass the four divisibility tests at every prime \(p\le v\). On a fixed refinement every sufficiently large parameter also passes all primes above the second cutoff below. These bounds concern two ranges of primes. An exact example fails in the interval between them. [Proof of both bounds](PrimeRanges.md)

Take positive \(v\equiv862402519\pmod{3758541212160}\) and put

\[
 T=\frac{193v^2-1177191677}{72502724},\qquad
 a=\frac{73T^2-7093}{180},\qquad
 m=\frac{a^2-109}{12},\qquad N=\frac{m^2-73}{24}.
\]

The four sites are \(N,N+1,N+2,N+3\). For each site \(s\) the test at \(p\) compares \(v_p(s)\) to \(v_p\binom{2s}{s}\). With \(W=N(N+1)(N+2)(N+3)\), the same two prime ranges also handle the ordinary Erdős #396 test \(W\mid\binom{2(N+3)}{N+3}\) and the squared test \(W^2\mid\binom{2(N-1)}{N-1}\). The large-prime cutoff is \(p>\sqrt{(m+1)/\sqrt{48}}\). Within the first progression, a positive proportion passes every prime through \(v\) and can fail above \(v^{3.965}\) only on \(m+1\), at the fourth site. [Fourteen congruences giving the refined progression](upper_cutoff.py) · [Kernel-checked upper carry](FourthSiteRange.lean) · [Independent audit](RangeAudit.md)

The new quadratic change splits \(a^2-193\) into two irreducible quartics on integer parameters. Each outside factor retains its earlier factorization after composition. The obstruction to making the three factorizations simultaneously reflect in a common variable thus has a precise boundary. Two positive-rank elliptic curves give rational input sites for both 97 and 193. The new integral family realizes the 193 split. [Exact factors and Lean construction](IteratedQuartic.md) · [Rational centers and integral progressions](IteratedSplits.md) · [Classification of all quadratic changes](SecondQuadratic.md) · [Prior rational-point obstruction](../four-site-obstructions/README.md)

At \(v=17604435241\) all four sites, the descending product and the squared product pass at **every prime**. Both neighbors outside that run fail. On the same family a different parameter has a certified zero-carry prime dividing the last degree-eight factor. These calculations concern particular large integers. The existence of infinitely many complete four-site successes remains open. [Exact witnesses, failures and verification](FiniteSample.md)

The remaining factor is \(a^2-97\). A further quadratic substitution that splits it would give a rational point on an explicit genus-three curve. No integer value of the new central parameter gives such a point, with no upper bound on that integer. The associated genus-two Jacobian has rational torsion of order two and has no elliptic quotient even over an algebraic closure. A proof that its rational rank is zero would settle this particular approach. The proof gives the number field and local data for that calculation. [Integral exclusion and Jacobian](Fixed193Orbit.md)

This research is credited to @kaleidoKurt. It develops the earlier four-site pencil and Johan Land's three-site method. The necessary hyperelliptic condition for a quadratic substitution is due to Bober, Fretwell, Martin and Wooley. The elliptic data, explicit integral iterates, prime bounds, and finite witnesses here concern this particular route to the Erdős conjectures. [Earlier pencil and sources](../four-sites/README.md) · [Land's manuscript](https://github.com/beetree/math_erdos_727/blob/2c0f2bbbbba46f82011a232233bd0c852c197439/erdos_727_partial_proof.tex) · [Bober et al., Theorem 6.1](https://www.math.purdue.edu/~twooley/publ/20171004smoothpoly.pdf#page=15)

The polynomial, residue, elliptic and finite-field certificates run with Python's standard library. Run `python3 -BS upper_cutoff.py` to replay the fourteen congruences and the carry proportion. The independent `replay_ranges.py` uses SymPy. Compile `IteratedQuartic.lean` first, then `Concrete193.lean` and `FactorDegree.lean` with its compiled output on the search path. `FourthSiteRange.lean` imports Mathlib directly. The four Lean files use the project's pinned Lean 4.33.1 and Mathlib.
