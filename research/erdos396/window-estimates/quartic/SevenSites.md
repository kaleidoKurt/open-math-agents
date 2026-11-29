# A polynomial family for the first open width

Put \(D=98304\) and choose \(T\equiv39\pmod D\). Define
\[
 a=(T^2-133)/4,\qquad m=(a^2-77)/4,\qquad N=(m^2-1)/24.
\]
These are integers and \(m\equiv11\bmod24\). Write \(C(n)=\binom{2n}{n}\), \(W_d(n)=\prod_{j=0}^{d-1}(n-j)\). At a prime \(p\), the ordinary test asks for \(v_p(W_d(n))\le v_p(C(n))\). The factorial-square test at the same right endpoint asks for \(2v_p(n!)\le v_p((2(n-d))!)\).

**Theorem.** Among \(X<T\le2X\) on this progression the following lower limiting proportions pass at every prime \(p\le T\log T/\log\log T\). Both tests pass at every listed endpoint.

| Width | Right endpoints | Lower proportion |
|---|---|---:|
| 19 | \(N\) | 0.855892585 |
| 19 | \(N,N+1,N+2,N+3\) | 0.850864840 |
| 57 | \(N\) | 0.773578118 |
| 76 | \(N,N+19\) | 0.687834956 |

More than 48.77% also pass both width-76 windows at every \(p>T^{8-1/800}\). At seven specified rows of the first width-19 window every sufficiently large parameter passes the primes above \((\sqrt{19}/4+\epsilon)a\), for each fixed \(\epsilon>0\). Three additional rows of the width-76 pair have comparable deterministic cutoffs. A complete pair would imply \(((N+19)!)^2\mid(2N)!\). The unrestricted pair and the original conjectures remain open. [Two-endpoint implication](../extraction/finite/PairedEndpoints.md) · [Submitted density reduction](https://github.com/lefttosolve2/open-math-agents/pull/108618)

**Finite result.** On the broader set \(25\le T\le149000,\ T\bmod48\in\{9,21,27,39\}\), none of the 49,656 endpoints \(N,N+1,N+2,N+3\) passes the complete ordinary width-19 test. Each failure has a certified prime and is also a failure of the same-width factorial-square test. The verifier computes each factorial valuation from Legendre's formula and verifies the primality of every witness by trial division or recursive Lucas certificates. It uses only the Python standard library. [Verifier](./verify_seven.py) · [Compressed certificates](./seven_exclusions.json.gz)

## Passing from a row to a window

For sufficiently large \(X\) all these endpoints are positive. At \(p>152\) only one of the rows \(N-i,\ -19\le i\le75\), can be divisible by \(p\). For a window that contains it, write its endpoint \(n=z+c\), where \(z=N-i\), \(p\mid z\), \(0\le c\le75<p/2\). Each residue \(z\bmod p^j\) is a multiple of \(p\). Adding \(c\) neither wraps it around \(p^j\) nor moves it across the halfway mark, since \(2c<p\). Kummer's formula therefore gives exactly the same number of carries on doubling \(z\) and \(n\). A single count at the occupied row handles every window containing it. The same-width recurrence shows that for \(p>2d\) the square and ordinary tests agree at full exponents. At each fixed prime the pushed-forward Haar measure under a nonconstant integral polynomial is absolutely continuous. The exceptional set where a derivative vanishes is finite, and on sufficiently small balls elsewhere the map is a scaled isometry. Almost every output has finite valuation at each fixed translate and arbitrarily many carries on doubling. Finite digit approximation gives relative density one for all tests at any fixed finite set of primes, also at \(p=2\). [Carry transport in Lean](./SevenSiteCarry.lean) · [Same-width recurrence](../extraction/finite/pell/EqualWidths.md)

## Mean count at the smaller primes

Write
\[
 P(T)=T^8-532T^6+103670T^4-8755124T^2+270828753,\qquad N=P(T)/D .
\]
Factor each \(P-Di\) into monic irreducibles over \(\mathbb Q\). The factors are simple and mutually distinct across the specified rows. For each factor \(F\), mark \(k=1,\dots,7\) by **D** if the remainder of \(P^{(k)}/k!\) modulo \(F\) is nonconstant and **C** if it is a nonzero rational constant. Direct calculation gives the counts below. [Exact factorization and rational bounds](./seven_sites.py)

| Offsets \(i\) | DDDDDDD | DCDCDCD | DCDDDDD | CCCCCCC |
|---|---:|---:|---:|---:|
| \(0,\ldots,18\) |21|10|2|4|
| \(-3,\ldots,18\) |24|10|2|4|
| \(0,\ldots,56\) |63|11|2|6|
| \(-19,\ldots,75\) |102|13|2|6|

Here are the estimates that convert this calculation into proportions. Remove the finite set of primes dividing any discriminant, denominator, resultant or fixed modulus. Each incident prime is then on a simple root of a unique factor. The prime ideal theorem in \(\mathbb Q[T]/F\) and partial summation give reciprocal root mass tending to \(\log(v/u)\) on \(X^u<p\le X^v\) for \(0<u<v\). Hensel lifting and an interval count show that a repeated prime in \(P_0<p\le2X\) costs \(O(1/P_0)+o(1)\) of the parameters. One may subsequently send \(P_0\) to infinity.

Set \(x=\log p/\log X\), \(h=\lfloor8/x\rfloor\). On compact exponent intervals away from the transition points, retain all fractional-part tests \(\{(N-i)/p^j\}\ge1/2\) at \(9\le j\le h\). For \(j=k+1\le8\) retain each D level and each C level with \(x<k/(k+1)\). They are jointly equidistributed in the average weighted by the reciprocal primes and their roots. In detail, parameterize \(T=39+Ds\), \(s=R+pv\) on its root class. The polynomial \(N-i\) in \(s\) is integral, and the interval for \(v\) has length \(H\asymp X/p\). If a Fourier frequency above level eight is active, the smallest such level \(j\) gives the leading coefficient of size \(\asymp p^{8-j}\) in absolute value modulo integers. Weyl's bound applies since \(H^8p^{8-j}\) and \(p^{j-8}\) grow as positive powers. If the highest active level is \(j=k+1\le8\), its coefficient of \(v^k\) is the derivative residue over \(p\), up to a fixed nonzero multiplier. At a C level its reduced denominator is \(p\), and \(H^k/p\) grows as a positive power. At a D level the residue comes from an irrational algebraic number. For each fixed nonzero integer multiplier \(b\), the roots for which that multiple of the coefficient is within \(X^{-\eta}\) of an integer have total reciprocal-prime weight \(o(1)\). In \(Y<p\le2Y\) they give integers \(|w|\le2Y X^{-\eta}\) with \(p\) dividing a fixed nonzero minimal-polynomial value at \(w\). Each such value allows \(O(1)\) primes in the band. Bounded van der Corput differencing and the geometric series estimate now give cancellation for sufficiently small \(\eta\). The argument applies after restricting primes to any fixed reduced residue class. The small-exponent tail follows by taking complete Hensel blocks of the first \(\lfloor\log_p(cX)\rfloor\) digits. Their no-carry proportion decays geometrically in that number. At the upper endpoint the harmonic mass of \(X^{1-\epsilon}<p\le2X\) is \(O(\epsilon)+o(1)\), and the sum of the interval-counting errors is \(O(\pi(2X)/X)\). [Detailed equidistribution and boundary estimates](./CarryBudget.md) · [Constant-derivative levels](./OcticRefinement.md)

### Linear factors above their equidistribution thresholds

The linear roots are among \(s=13,-13,11,-11,9,-9\). For the root \(s\) of \(P-Di\), write \(V=T-s\), \(c_k=P^{(k)}(s)/k!\), and \(L_j(V)=\sum_{k\ge j}c_kV^{k-j}\). At an incident prime \(p\mid V\), the contribution to \((N-i)/p^j\) from terms of degree at least \(j\) is \(L_j(V)(V/p)^j/D\). Its fractional part is the residue
\[
 L_j(39-s)(39-s)^j(p^{-1})^j\bmod D
\]
divided by \(D\). For \(x>(j-1)/j\), the omitted part tends to zero with the sign of \(c_{j-1}\), since \(T-s>0\), the constant term vanishes, and these derivatives are nonzero. At residue zero a negative correction gives a carry. At residue \(D/2\) a positive correction gives a carry. Thus each of these levels gives a fixed carry decision for every reduced prime class modulo \(D\).

The fractions of prime classes still missing a carry after \(f=0,1,\ldots,7\) such levels, starting with \(j=2\), are as follows. After the displayed initial entries every fraction is zero.
For \(13,-13,11,9\) the list is \(1\). For \(-11\) it is \(1,1,1/2\), and for \(-9\) it is \(1,1,1,1\). These counts use all \(\varphi(D)=32768\) units. The prime number theorem in arithmetic progressions gives their weights. Joint equidistribution of the remaining levels holds on each of these classes.

Let \(u_F(x)\) be the number of retained levels among \(2,\ldots,8\). Let \(b_F(x)=1\) for nonlinear factors, and for a linear factor use the fraction just computed after \(7-u_F(x)\) fixed levels. The first moment for primes with deficient valuations gives the lower bound
\[
 1-\int_0^1\sum_F b_F(x)2^{\,8-\lfloor8/x\rfloor-u_F(x)}\,\frac{dx}{x}.
\]
The checker partitions at \(x=8/h\) and \(k/(k+1)\), encloses logarithms on each cell by the positive series for \(2\operatorname{arctanh} z\), and bounds the remaining geometric tail. It verifies each displayed decimal lower bound using rationals. Finally any nondecreasing \(f(T)=o(\log T)\) permits extension from \(p\le T\) to \(p\le Tf(T)\). In the additional range \(p>X\), a degree-eight row hits at most eight parameters in the dyadic interval per prime. The total is \(O(\pi(2X f(2X)))=o(X)\), also negligible relative to the fixed progression.

## Large prime divisors

At \(i=0,1,2,5,7,12,15\), put \(24i+1=r^2\), with either sign of \(r\). For \(p\mid m-r\) write \(b=(m-r)/p\). The exact relation is
\[
 \frac{N-i}{p^2}=\frac{b^2}{24}+\frac{r(m-r)}{12p^2},\qquad b^2\equiv(11-r)^2\bmod24 .
\]
At large \(p\) with \(p^2>m+|r|\), the incidence is simple. The signed factors giving a baseline on the wrong side for a small correction have \(r=1,-7,11,-11,13,-19\). In \(4(m-r)=a^2-(77+4r)\) the constants \(77+4r\) are \(81,49,121,33,129,1\) respectively. The four squares give factors of size at most \(a+O(1)\). For the other two,
\[
 64(m+11)=(T^2+2T-131)(T^2-2T-131),\quad
 64(m-13)=(T^2+4T-125)(T^2-4T-125).
\]
Each displayed quadratic is divisible by four, so these primes have size at most \(a+O(\sqrt a)\). The signed cases \(r=-13,-17\) also split over \(a\). For the remaining \(r=-1,5,-5,7,17,19\), the inequalities on \(p^2/a^2\) sufficient for a carry have limiting thresholds \(1/24,5/24,5/8,7/16,17/24,19/16\) respectively. They follow by inserting \(b^2\bmod24\) in the formula and bounding the correction by the distance to the next boundary. This proves the seven-row cutoff.

For the two-endpoint pair, three further rows with positive square roots \(29,37,41\) occur at \(i=35,57,70\). For \(s=29,41\) the residues for \(r=-s,s\) are respectively 16 and 12; \(p^2>s(m+s)/2\) works for both. At \(s=37\), \(4(m-37)=(a-15)(a+15)\). The \(r=-37\) residue is 0 and \(p^2>37(m+37)/6\) suffices. The three resulting cutoffs, in units of \(a\) and up to any fixed positive \(\epsilon\), are \(\sqrt{29/8},\sqrt{37/24},\sqrt{41/8}\).

Across *all* rows, factors of degree at most four have size \(O(X^4)\). For each of the 80 irreducible octics in the pair, require a divisor prime \(X^{1/20000}<q\le X^{1/50}\). The limiting reciprocal root mass is \(\mu=\log400\). Bonferroni's upper bound through order 40 for the event of missing all of them agrees, up to \(o(1)\), with the same truncation of the independent product. Indeed the Chinese remainder theorem gives total error \(O(8^{40}X^{40/50-1})\), with a fixed factor for the progression. The independent product tends to \(e^{-\mu}\), since the largest root weight tends to zero. The next symmetric sum is at most \((\mu+o(1))^{41}/41!\). Subtracting \(80(1/400+6^{41}/41!)\) from the width-76 result still leaves more than 0.4877. Each octic's other prime divisors are then \(O(X^{8-1/20000})<T^{8-1/21000}\) for large \(X\). This proves a first two-range bound.

The complementary-factor sieve gives the sharper cutoff in the theorem. For a fixed irreducible polynomial of degree \(e\ge2\) on a fixed progression, the upper limiting mean incidence of primes above \(X^{e-\delta}\) is at most \(-2\log(1-\delta)\) for \(0<\delta<1\). This is the unrestricted sieve with local root counts from the prime ideal theorem. Subtracting the losses of all 80 octics at \(\delta=1/800\) leaves more than 0.4877. At \(\delta=1/250\) the surviving proportion is still greater than 0.0465. All factors of lower degree are already below these cutoffs. [Proof for general degree](../extraction/finite/iterated-four-sites/PrimeRanges.md) · [Complementary-factor sieve](./LandSignedSieve.md)

There is also a density-one simplicity result across all 95 rows. Fix \(0\le\eta<1/4\). Outside \(o(X)\) parameters no incident prime \(p>X^{7/2}/(\log X)^\eta\) occurs twice in a row. Put \(d_i=24i+1\ne0\). For square \(d_i\), the factors \(m\pm\sqrt{d_i}\) have bounded common divisor and size \(O(X^4)\); a repeated such \(p\) is impossible for large \(X\). For nonsquare \(d_i\), a repeat gives \(m^2-d_i=c p^2,\ 1\le c\le Y=O(X(\log X)^{2\eta})\). Every prime dividing \(c\) away from \(2d_i\) splits in \(\mathbb Q(\sqrt{d_i})\), so the ordinary upper-bound sieve for integers avoiding inert primes gives \(O_i(Y/\sqrt{\log Y})\) choices. For square \(c\), factoring the difference of squares bounds the possibilities for \(m\) by a constant. Otherwise \(m+p\sqrt c\) generates an ideal dividing \((d_i)\) in a real quadratic field. Uniformly in that field there are \(O_i(1)\) such ideals by prime-ideal factorization. For each ideal, the ratios of distinct increasing generators here are totally positive norm-one units and hence at least \((3+\sqrt5)/2\). This holds also for \(d_i<0\) because their conjugates then all have negative sign. All generators have size between two fixed positive multiples of \(X^4\); each determines \(m\) and the positive parameter \(T\). This yields \(O_i(X(\log X)^{2\eta-1/2})=o(X)\) repeats. [Upper-bound sieve and norm-equation argument](./QuarticRepeats.md)

At \(T=98343\), the prime \(23474617\) lies in the intervening range and rules out each of the four width-19 endpoints. The unbounded-width requirement still needs endpoints passing all primes.
