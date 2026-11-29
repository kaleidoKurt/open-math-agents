# Eight of the nineteen rows at large primes

For infinitely many parameters \(a\equiv19\bmod24\), put \(m=(a^2-77)/4\), \(N=(m^2-1)/24\). For every fixed \(\epsilon>0\) and all sufficiently large parameters in the progression constructed below, the rows
\[
 N-i,\qquad i=0,1,2,3,5,7,12,15
\]
supply every required prime valuation at \(p>(1/(2\sqrt2)+\epsilon)a^{3/2}\). At the seven rows other than \(i=3\), a fixed refinement gives the stronger cutoff \(p>(\sqrt{19}/4+\epsilon)a\). For the pair of width-76 windows with endpoints \(N,N+19\), rows 35, 57 and 70 also pass above the first cutoff. Here a row supplies its valuations when \(v_p(N-i)\le v_p\binom{2(N-i)}{N-i}\). The carry-transport identity gives the same conclusion at each nearby endpoint whose window contains it. [Seven-row estimates and transport](SevenSites.md)

The first progression in the seven-row proof has a genuine extra-row failure at its parameter \(39\). The prime \(14869\) divides \(N-3=37707784\), exceeds \(a^{3/2}\), and contributes zero carries at \(N\). The new family removes that large-prime obstruction uniformly. Other rows and smaller primes still occur in the full test.

A rank-zero elliptic descent proves that no rational quadratic substitution that splits \(a^2-33\) can split both exceptional eighth-row factors \((a\pm2)^2-73\). Splitting just one of them alongside the first seven rows remains open. [Proof and exact certificate](EighthFactor.md)

## Finding the progression

The signed factors \(m+11,m-13\) in the seven-row calculation require factoring \(a^2-33\) and \(a^2-129\). To split both, set
\[
 a=(z^2-129-w^2)/(2w),\qquad q^2(1-q^2)w^2=33-129q^2 .
\]
Then
\[
 a^2-129=(a+w-z)(a+w+z),\qquad
 a^2-33=(a+q^2w-qz)(a+q^2w+qz).
\]
The earlier choice \(w=2\) cannot give \(a\equiv19\bmod24\): it would require \(z^2=4a+133\equiv2\bmod3\), and a rational square root of an integer is integral. The new congruence gives the favorable signs for the eighth row.

To find another \(w\), use the quartic \(y^2=(33-129q^2)(1-q^2)\). With \(x=192/(q-1)\), \(Y=192y/(q-1)^2\), it becomes
\[
 Y^2=x^3+612x^2+99072x+129\cdot192^2.
\]
The point \((-384,576)\) comes from \(q=1/2\). Tripling it, returning to the quartic and taking absolute values gives
\[
 q=15577/34346,\qquad w=h/k=1731828358/275292321 .
\]
The displayed numbers also verify the equation directly. Write \(z=Z/k\). Choose
\[
 Z\equiv 8535652785248627\pmod{48hk}.
\]
Then \(a=(Z^2-h^2-129k^2)/(2hk)\) is integral and congruent to 19 modulo 24. This follows by reduction of the numerator modulo \(48hk\); the base value is \(a_0=76409004441691\). All four factors in the two identities have size \(O(a)\) in fixed rational denominators. To achieve the seven-row constant in the theorem, clear their denominators in the integral progression parameter \(v=(Z-Z_0)/(48hk)\). For any finite list of the resulting nonconstant integer polynomials \(H\), choose an integer \(v_0\) large enough that all \(|H(v_0)|\) exceed the desired fixed multiples of their respective leading size constants. Restrict \(v\equiv v_0\bmod\prod_H |H(v_0)|\). Then \(H(v_0)\mid H(v)\); each prime divisor of \(H(v)\) is fixed or at most \(|H(v)/H(v_0)|\). This makes every such prime at most any prescribed positive constant times \(a\) for large \(v\). All other signs at the seven rows satisfy the same proof as before since \(m\equiv11\bmod12\). The bounds on the three additional rows of the width-76 pair also use only this congruence and \(4(m-37)=a^2-225\). [Signed-factor cases](SevenSites.md)

## The extra row

At \(i=3\), write \(F_\pm=m+2\pm a\). Their product is \(24(N-3)\). Their difference is \(2a\), and \(4F_\pm=a^2\pm4a-69\). A common prime at odd \(p\) divides \(69\). For \(F_\pm=bp\), \(p>3\), the exact second-level fraction is
\[
 \frac{N-3}{p^2}=\frac{b^2}{24}\mp\frac{aF_\pm}{12p^2}.
\]
Since \(p^2\equiv1\bmod24\), \(a\equiv19\bmod24\) and \(m\equiv11\bmod12\), the respective residues of \(b^2\) are 16 and 12. The minus correction at \(F_+\) is less than \(1/6\) if \(p^2>aF_+/2\). The plus correction at \(F_-\) is less than \(1/2\) if \(p^2>aF_-/6\). Since \(F_\pm\sim a^2/4\), the claimed common cutoff makes the fractional part exceed \(1/2\) in both cases. Also \(p^2>F_\pm>0\) there for large \(a\), so only one carry is needed. The quadratic row factorization follows the four-site analysis of the \(77\) pencil. [Earlier fourth-site identity and acknowledgments](FourSites.md)

## Simultaneous estimates below the parameter

The degree-eight root calculation on this new progression has no linear factors. The numbers of irreducible factors of the three derivative types DDDDDDD, DCDCDCD and DCDDDDD are respectively \((21,12,2)\) on \(0,\ldots,18\); \((24,12,2)\) on \(-3,\ldots,18\); \((63,14,2)\) on \(0,\ldots,56\); and \((102,16,2)\) on \(-19,\ldots,75\). A fixed refinement preserves the factor degrees, derivative types and pole orders. The prime-root argument and rational integrals already proved therefore apply, with \(b_F=1\) for every factor.

For \(X<Z\le2X\) on either fixed progression, the ordinary and same-width factorial-square tests pass for every prime through \(Z\log Z/\log\log Z\) on lower limiting proportions greater than **0.835953365** at width 19, **0.830925620** at all four adjacent width-19 endpoints, **0.745182458** at width 57, and **0.659439296** at both width-76 endpoints. These conclusions can be imposed at the same time as the deterministic high-prime statements. They leave the intervening primes unresolved. [Exact chart, factorization and integration](eight_rows.py) · [Prime estimates](SevenSites.md)
