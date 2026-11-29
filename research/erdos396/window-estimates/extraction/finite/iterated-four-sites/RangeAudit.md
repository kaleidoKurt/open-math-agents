# Degree-sixteen prime ranges

Let \(m\equiv11\pmod{24}\), let \(p>3\) be a prime dividing \(m+1\), and put \(s=(m^2-1)/24\). If \((m+1)^2<48p^4\), then
\[
 v_p(m+1)=v_p(s)=1\le v_p\binom{2s}{s}.
\]
The [pinned Lean proof](FourthSiteRange.lean) also gives the exact levels. For \(m+1<6p^2\) it proves \(2(s\bmod p^2)\ge p^2\). For \(m+1>6p^2\) it proves \(2(s\bmod p^4)\ge p^4\). Integral \((m+1)/p^2\) would be 12 modulo 24, hence at least 12, contradicting the size bound. This excludes the boundary value 6. A short argument on the upper interval is that \(m\) is odd, so \(m+1>6p^2\) implies \(m\ge6p^2+1\). Consequently \(36p^4<24s<48p^4\), which forces the level-four carry. The final theorem's type explicitly includes the natural-number quotient. The module prints the axiom audit.

## Transfer to the product of sites

Write \(s_i=N+i\) for \(0\le i\le3\) and \(W=\prod_i s_i\). If \(p>7\) divides exactly the site \(s_i\), the denominator terms in the four central-binomial recurrences have total valuation \(v_p(s_i)\). Every numerator is a unit, since \(2s_j-1\equiv 2(j-i)-1\pmod p\), a nonzero odd number of absolute value at most 7. Therefore
\[
 v_p C(N+3)=v_p C(s_i)=v_p C(N-1)-v_p(s_i),\qquad v_p W=v_p(s_i).
\]
This proves precisely the equivalence of the self-divisibility test, the one-copy test at \(N+3\), and the two-copy test at \(N-1\).

At the remaining fixed primes, the recurrence equivalence need not hold individually. The separate density-one argument in [PrimeRanges.md](PrimeRanges.md) suffices on every fixed positive-density parameter progression. For any fixed prime, the valuation of the nonzero site product is finite almost everywhere on the local parameter ring. Each individual index polynomial, including \(N-1\) and \(N+3\), has nonzero derivative outside a finite set, and hence sends Haar measure to an absolutely continuous measure there. Almost every output has infinitely many carries on doubling. Approximating finitely many such requirements by finite digit conditions gives each desired product inequality outside a density-zero set. No independence between the different indices is required.

## Computational audit and analytic scope

An [independent rational replay](replay_ranges.py) factors the four sites directly over \(\mathbb Q\). It finds fourteen distinct quartics and one octic, all coprime, and verifies nonconstant remainders for derivatives 1 through 15 at every factor. It independently matches each quartic to its fixed prime power, checks its congruence on the combined progression and the strict leading-coefficient bound. Separate rational logarithm bounds give \(0.9999473710236959\) and \(0.0023863970154644\), rounded. The small-prime proportion relies on the root-weighted digit argument, and the last bound additionally relies on the complementary-factor upper sieve. These analytic steps are conventional proofs. The checks establish the stated ranges of primes and leave the middle range open.
