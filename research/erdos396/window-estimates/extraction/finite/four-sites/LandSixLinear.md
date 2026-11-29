# A Land quartic with six linear factors and three possible failed primes

Put \(s=108,\ D=2521,\ Q=840(2s)^2=39191040\) and take \(X<a\le2X\), \(a\equiv16273\bmod Q\). Set
\[
 m=(a^2-14185)/216,\qquad N=(m^2-2521)/840,\qquad n=N-1 .
\]
These are integers and \(m\equiv349\bmod840\). The four rising-window terms at \(n\) are \(N,N+1,N+2,N+3\). The lower limiting proportion of the stated parameter progression for which

* all four squared-window demands pass at every \(p\le X\),
* all six linear factors pass at every prime,
* and at most three primes \(>X\) fail in the complete four-term square,

exceeds \(0.336319\). On this same set, the two middle terms \(N+1,N+2\) pass the squared-window demands completely. Every possible failure at the other sites lies on \(m-1,F_+,F_-\), with \(F_\pm=m+108\pm a\). For a subfamily of lower limiting proportion \(>0.022983\), every failure lies in \(X<p\le X^{13/8}\). A subfamily of lower limiting proportion \(>0.000198\) restricts the interval further to \(X<p\le X^{1.604}\). These are relative bounds in a quartic parameter family.

## Factorizations and signed residues

More generally \(m=(a^2-s^2-D)/(2s)\) for any fixed positive rational \(s\) gives \((m+s+a)(m+s-a)=m^2-D\). No square constraint on \(s/2\) is necessary. To split an old sign \(m+c\) into two linear factors, it suffices that \(r^2=s^2-2cs+D=(s-c)^2+D-c^2\) be a rational square. For integer \(s\), any such \(s\) occurs among the finitely many factor pairs of the fixed nonzero integer \(D-c^2\).

At \(s=108,D=2521\), the following six linear factors occur:
\[
 216(m+29)=(a-89)(a+89),\quad
 216(m-29)=(a-143)(a+143),\quad
 216(m+41)=(a-73)(a+73).
\]
The other old quadratic factors are \(m+1,m-1,m-41\). The two new ones are \(F_\pm=((a\pm108)^2-2521)/216\). All five are irreducible. The original three old site numerators are \(840(N+i)=m^2-r_i^2\) for \(r_i=41,29,1\). The new numerator is \(840N=F_+F_-\). Thus \(N+1\) uses the split sign \(m+41\) and the favorable quadratic \(m-41\). Both signs at \(N+2\) split.

For each \(p>X\) dividing \(F=m+c\) put \(F=bp\). The second-digit fractional part at its own site is that of \((b^2-2cb/p)/840\). The error in the numerator is less than \(2\) for large \(X\) since \(F\le (1/54+o(1))X^2\) and \(|c|\le41\). For \(F_\pm=bp\) it is \((b^2\mp2ab/p)/840\); when \(p>X^{3/2}\) the error in the numerator is \(<1\) for large \(X\). The actual residue counts for \(b^2\bmod840\) on the 192 possible unit classes of \(p\) are

| factor | residues and counts | adverse count |
|---|---|---:|
| \(m+1\) | \(700\), 192 | 0 |
| \(m-1\) | \(144,456,576,624,744,816\), 32 each | 32 |
| \(m-41\) | \(616,784\), 96 each | 0 |
| \(F_+\) | \(700\), 192 | 0 above \(X^{3/2}\) |
| \(F_-\) | \(144,456,576,624,744,816\), 32 each | 32 above \(X^{3/2}\) |

Each quadratic is \(<X^2\) for large \(X\), so it contributes at most one such prime, to exponent one. Large primes cannot divide two distinct factors or two distinct sites, by the fixed resultants and site differences. At \(p>2\cdot4\) incident to the single site \(q=n+i\), the central binomial recurrence gives \(v_p(C_n)=v_p(C_q)+v_p(q)\), since the intervening odd numerators \(2j-1\) are nonzero modulo \(p\). Thus one carry at \(q\) suffices for the squared-window demand. Fixed exceptional primes pass the complete demand with parameter density one, by the polynomial pullback argument in the linked small-prime proof.

## Small primes and upper endpoint

Write \(B=-14185\) and \(P_i(a)=Q(N+i)=(a^2+B)^2+216^2(840i-2521)\). The full [root-progression proof](./LandQuadraticRange.md) applies. On an old quadratic root \(R^2\equiv d_c=14185-216c\bmod p\), the coefficients controlling levels \(2,3,4\) reduce to \(-864cR,\ 6d_c+2B,\ 4R\). The middle integer is nonzero at each of \(c=1,-1,-41\), and the other two are nonconstant linear residues. On a root of a new quadratic \(R^2+uR+v\equiv0\) with \(u=\pm216,\ v=9143\), the three reduced coefficients are \(4((u^2-v+B)R+uv),\ -6uR-6v+2B,\ 4R\). Each is nonconstant since \(u^2-v+B=2s^2\ne0\). All six prior mechanisms apply unchanged: the high-coordinate fourth derivative, fixed algebraic norm for nonconstant residues, second derivative for an old level 3 through \(X^{2/3}\), complete blocks at small exponents, Hensel control of squared large primes, and fixed-prime null sets. Consequently the two new factors have exact subparameter mean \(T(1/4)\) each, and the three old factors have upper mean \(2T(1/4)-T(1/6)\) each.

For the six linear roots \(r\), the sign and phase enclosures of [the linear calculation](./LandQuartic.md) use \(A_1=4r(r^2+B),\ A_2=6r^2+2B,\ A_3=4r,\ A_4=1\), all nonzero. For a unit prime class the fractions missing all frozen levels, as these are added in order \(2,3,4\), are

| root | first | first two | first three |
|---:|---:|---:|---:|
| \(89\) | \(1/2\) | \(1/4\) | \(91/729\) |
| \(-89\) | \(1/3\) | \(1/6\) | \(1/12\) |
| \(143\) | \(40/81\) | \(20/81\) | \(10/81\) |
| \(-143\) | \(1/2\) | \(1/4\) | \(0\) |
| \(73\) | \(2/3\) | \(2/3\) | \(1/3\) |
| \(-73\) | \(40/81\) | \(20/81\) | \(10/81\) |

The exact checker works on the least common multiple of the three reduced denominators before enumerating units. This is equivalent to uniform units modulo \(Q\), by surjectivity and equal fiber size. Finitely many primes dividing \(Q\) have already been removed. The integrated six-linear cost is \(<0.306479\), the five-quadratic cost through \(X\) is \(<0.357203\), and their joint outward enclosures leave \(>0.336319\). [Rational and residue verifier](./land_s108.py)

Above \(X^{2-\beta}\), \(0<\beta\le1/2\), only \(m-1\) and \(F_-\) can fail. Their fields are generated by \(\sqrt{14401}\) and \(\sqrt{2521}\). Each radicand has an odd prime factor outside 840 to odd order. The [signed complementary-cofactor upper sieve](./LandSignedSieve.md) bounds the upper mean of these deficiencies by \(-(2/3)\log(1-\beta)\), since the two adverse unit-class fractions sum to \(1/3\). For \(\beta=1/2\) the same deterministic bound holds on the exact endpoint scale and the switch inequality still applies. Subtracting the upper mean gives the two cutoff proportions stated above.

The lowest upper-range target sufficient to prove full four-site positivity using this first-moment calculation is an upper limiting mean of all three residual governor failures \(<0.336319\) over \(p>X\). With the explicit high-prime sieve removed at any fixed \(\beta\le1/2\), it suffices to bound their summed mean on \(X<p\le X^{2-\beta}\) by \(0.336319+(2/3)\log(1-\beta)\), provided this number is positive. The two new signs have a moving second-digit perturbation for \(X<p<X^{3/2}\). An incidence mass alone over this interval therefore does not yet provide the modeled carry savings.
