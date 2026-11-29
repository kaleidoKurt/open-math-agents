# Carries at growing primes on the Pell ray

Put \(\alpha=5+\sqrt{24}\), \(\alpha^r=U_r+\sqrt{24}W_r\),
\(n_r=2+49W_{2r}^2\), \(D_L(n)=\prod_{j=0}^{L-1}(n-j)\), and
\(\kappa_p(n)=v_p\binom{2n}{n}\). All densities below count the **indices**
\(r\). The width \(L\) is fixed; \(L=19\) is the application.

**Audit of the supply proof.** The homogeneous cyclotomic factors
\(F_z=\Phi_z(\alpha,\alpha^{-1})\) are integral. For the least index
\(z=z(p)\) with \(p\mid W_z\), the full initial power \(p^{v_p(W_z)}\)
divides \(F_z\), since no proper-divisor factor contains \(p\).
Later indices \(zk\) add exactly \(v_p(k)\), by the indicated binomial
expansion. For \(p=2,3\), reduction of \((5+T)^m\) with \(T^2=0\)
gives \(W_m\equiv m5^{m-1}\pmod p\), and \(W_2=10,\ W_3=99\).
Thus \(z(2)=2,\ v_2(W_2)=1,\ z(3)=3,\ v_3(W_3)=2\).
The general lifting identity includes both. The bound at 7 absorbs the
extra factor 49 in the square. The difference
\(n_{r+h}-n_r=49W_{4r+2h}W_{2h}\) gives the claimed exact distance on
each chosen progression. Injection on each finite residue ring gives
surjection there. Thus each required high digit block is achieved at a
single class in the common parameter \(t\) and ordinary CRT applies.
The replay reproduced the five stated demands and digit starting
positions. [Supply proof](../supply/PellSupply.md)

## A density-one bound for the entire descending product

**Theorem.** Set \(B=\log r\). The indices satisfying
\[
 v_p(D_L(n_r))\le\kappa_p(n_r)
 \quad\text{for every }p\le
 B\exp\!\left(\frac{\log B}{120\log\log B}\right)
 \tag{1}
\]
have ordinary density one. The elementary argument alone gives all
\(p\le (\log r)/(1024\log\alpha)\). Density one carries over to every
fixed positive-step progression of indices.

Here is a more flexible dyadic statement. Write \(R/2<r\le R,\ B=\log R\),
\(Y=\exp(\sqrt B/100)\). Outside \(o(R)\) indices, every \(p\le Y\)
whose initial power satisfies \(p^{b_p}\le R^{1/512}\),
\(b_p=v_p(W_{z(p)})\), passes the entire descending test.

For \(p>3\) let \(\chi=(24/p)\). The reduction of \(\alpha\) lies in the
norm-one subgroup of the split or nonsplit quadratic algebra. This group
has order \(p-\chi\), and \(\alpha^{(p-\chi)/2}=\pm1\), as its only
elements of order dividing two are the two signs. Consequently
\(z\mid (p-\chi)/2\). In particular \(p\nmid z\).

First take \(p>\max(7,24L+1)\) in the dyadic statement. Put
\(H=\lfloor B/(4\log p)\rfloor\), so \(b_p\le H/32\) for large \(R\).
Only one row can be divisible by \(p\). There are three cases.

* When \(p\nmid W_{4r}\), split \(r=r_0+zt\) by its class modulo \(z\).
  Since \(\alpha^{2z}\equiv1\pmod p\), the difference formula gives
  \(v_p(n_{r_0+zt}-n_{r_0+zu})=b_p+v_p(t-u)\). Thus the digits of \(n_r\)
  in positions \(b_p,\ldots,b_p+H-1\) are uniform on a complete
  \(t\)-period \(p^H\). A uniform digit exceeds \(p/2\) with probability
  at least \(1/3\), and each such digit forces a carry. A binomial
  lower-tail bound gives at most \(e^{-H/32}\) for fewer than \(H/8\)
  such digits. The probability in the same period of any
  \(v_p(n_r-j)> b_p+\lfloor H/32\rfloor\) is at most
  \(L p^{-\lfloor H/32\rfloor}\), by the first digits of this block.
  Outside these exceptions the occupied demand is at most \(H/8\).
* If \(p\mid U_{2r}\), then \(24n_r\equiv-1\pmod p\). Divisibility of
  a row would require \(p\mid24j+1\), impossible here.
* Otherwise the singular case \(p\mid W_{4r}=2U_{2r}W_{2r}\) has
  \(p\mid W_{2r}\). Only \(j=2\) can contribute, if it is present.
  Let \(d=z/(z,2)\) and write \(r=dp^v t,\ p\nmid t\).
  Then \(a=v_p(W_{2r})=b_p+v\).
  The number of \(r\le R\) with \(v\ge\lceil H/32\rceil\) is at most
  \(R p^{-\lceil H/32\rceil}\).
  On each remaining stratum the unit
  \[
     \sigma^t W_{2dp^v t}/p^a,\qquad
     \sigma U_{2dp^v}\equiv1\pmod p,\quad \sigma\in\{-1,1\},
  \]
  induces an isometry and hence a permutation modulo every \(p^h\),
  carrying units to units. Indeed write
  \((\sigma\alpha^{2dp^v})^k=A_k+T B_k\).
  Lifting gives \(v_p(B_k)=a+v_p(k)\), while
  \(A_k\equiv1\pmod p\) gives \(v_p(A_k-1)=2v_p(B_k)\) for \(k>0\).
  In \(B_{u+k}-B_u=A_uB_k+B_u(A_k-1)\) the first term has strictly
  smaller valuation. This proves the isometry, including at \(u=0\).
  Squares of uniform units modulo \(p^{H+1}\) are uniform over the
  square units since every nonzero square modulo \(p\) has two roots
  and each root lifts uniquely. In particular the \(H\) digits above
  the units digit of \(49(W_{2r}/p^a)^2\) are independent uniform
  digits. Adding 2 below the stripped \(2a\) digits causes no carry
  there. The same binomial bound supplies at least \(H/8\) carries,
  sufficient since \(2a\le H/8\).

For each prime the nonsingular case incurs at most \(O(zp^H)\) boundary
indices from incomplete periods, and the last case at most
\(O(Hp^{H+1})\). The complete-period error is
\(O_L(R e^{-H/32}+R p^{-\lfloor H/32\rfloor})\), since
\(\sum_{v\ge0}1/(dp^v)\le 2\). Summing over \(p\le Y\) costs \(o(R)\):
\(p^H\le R^{1/4}\), \(z\le p+1\) and
\(H\ge25\sqrt B-1\). The term with a rounded exponent is
\(O(p^{O(1)}R^{-1/128})\) after division by \(R\).

For each of the finitely many smaller primes fix \(J\). The indices with
\(v_p(W_{4r})>J\) have upper density \(O_p(p^{-J})\) by the rank and
lifting formulas. On the complement, partition by the finite order of
\(\alpha\) modulo \(p^{J+1}\). On each progression the exact distance
formula in the supply proof gives uniform digits of \(n_r\) above a fixed
position \(c\). For any \(h\), the limiting proportion on which a row
valuation exceeds \(c+h\) is at most \(L p^{-h}\). For this fixed \(h\),
an arbitrarily long higher digit block gives at least \(L(c+h)\) carries
with limiting probability one. A digit \(p-1\) always suffices, including
at \(p=2\). Take \(h\to\infty\), then \(J\to\infty\).

The elementary numerical cutoff follows from
\(b_p\log p\le z\log\alpha\). To reach (1), Stewart's bound (5.4) gives
\[
 b_p\log p\ll_\alpha
 p\exp\!\left(\frac{-\log p}{51.9\log\log p}\right)(\log p)^2 .
 \tag{2}
\]
Indeed \(p>z\), \(p\mid F_z\) is primitive, and at \(p>3\) the prime
ideal is unramified while \(\alpha-\alpha^{-1}\) is a unit there.
The valuation in (5.4) is exactly \(b_p\). As \(p\to\infty\) so does \(z\)
because \(p\le W_z\). Formula (2) is \(o(B)\) uniformly for
\(B/(1024\log\alpha)\le p\le B\exp(\log B/(120\log\log B))\).
Dyadic summation gives ordinary density one. [Stewart, *On divisors of Lucas and Lehmer numbers*, §§1,5](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/s11511-013-0105-y.pdf)

There are unboundedly many actual square primes in the controlled range,
in the sense of convergence to infinity in density. Each sufficiently
large prime divisor \(\ell\) of \(r\) contributes a distinct primitive
prime of \(W_{2\ell}\), by Stewart's Theorem 1.1. For
\(\ell\le\log\log r/(3\log\alpha)\) this prime is at most
\((\log r)^{2/3}\). The number of such \(\ell\mid r\) tends to infinity in
density: first restrict to a fixed finite list of primes, use CRT to
obtain independent divisibility indicators, and then increase the list.
Their summed means diverge, and the summed variances do not exceed the
summed means. [Stewart, Theorem 1.1](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/s11511-013-0105-y.pdf)

## Positive lower density for larger cutoffs on the square

For every fixed \(K>1\), the indices passing the **square row** for all
\(p\le(\log r)^K\) have lower density at least \(e^{-\gamma}/K\).
One may simultaneously require \(N\mid r\) for any fixed \(N\), with
lower density at least \(e^{-\gamma}/(NK)\). Taking a supply primorial
for \(N\) adds the full prime-power bound \(n_r^\epsilon\).

On \((R/2,R]\), put \(Y_0=(\log R)^K+1\) and
\(H_0=\lfloor\log R/(2048N\log\alpha)\rfloor\).
Count \(r=Nhm\) with \(h\le H_0\) and all prime factors of \(m\) greater
than \(Y_0\). The representations are disjoint by unique factorization.
If \(p\le(\log R)^K\) divides \(W_{2r}\), then \(z(p)\mid 2Nhm\) and
\(z(p)\le p+1\) (with 2,3 immediate), so \(z(p)\mid2Nh\). Therefore
\(b_p\log p\le 2Nh\log\alpha\le\log R/1024\).
All those primes are eligible for the preceding dyadic theorem for large
\(R\). The fixed prime 7 is also included.

For \(h\le H_0\), the relative proportion of \(Y_0\)-rough \(m\) in
\((R/(2Nh),R/(Nh)]\) is uniformly \((e^{-\gamma}+o(1))/\log Y_0\).
For completeness, use both Bonferroni truncations of inclusion-exclusion
at consecutive orders near \(10\log\log Y_0\). The discrepancy for the
reciprocal-divisor sums is at most the exponential-series tail with
parameter \(\sum_{p\le Y_0}1/p=\log\log Y_0+O(1)\), which is
\(o(1/\log Y_0)\). All floor errors are \(O(Y_0^{O(\log\log Y_0)})=R^{o(1)}\).
Mertens' product theorem supplies the constant. Summing \(1/h\) gives
the claimed proportion on every dyadic interval; summing those intervals
gives the lower natural density. [Mertens, *Ein Beitrag zur analytischen Zahlentheorie*](https://doi.org/10.1515/crll.1874.78.46)

## A sparse family with an index-sized excluded-prime interval

For every \(\epsilon>0\), there are \(\gg_\epsilon R/\log R\) indices up to
\(R\) such that all square prime powers are \(\le n_r^\epsilon\) and every
square-row prime \(p\le c_\epsilon r\log r\) passes, with
\(c_\epsilon>0\). Any specified finite list of full \(D_{19}\) tests
can be included at the cost of changing constants. In this family all
the growing primes in this last range are excluded as divisors.

Fix a supply primorial \(N\). Enlarge the finite list \(S\) by the primes
dividing \(7W_{2N}\). Run the simultaneous lift at \(r_0=N\), choosing
\(D/N\) divisible by every \(p\in S\). Its final progression
\(r=N+D(t_0+Mu)\), \(M=\prod_{p\in S}p^{h_p}\), contains
\(r=N\ell\) for primes \(\ell\) in a reduced class modulo
\(Q=(D/N)M\): the class is \(1+(D/N)t_0\), and every prime divisor of
\(Q\) divides \(D/N\). A square divisor prime \(p\notin S\) must have
\(\ell\mid z(p)\mid(p-\chi)/2\), giving \(p=h\ell\pm1\) for even
\(h\). By the prime number theorem for the fixed reduced class,
\(\asymp_Q X/\log X\) candidates \(\ell\) lie in \((X/2,X]\).

For even \(h\le\log X\), the number of primes \(\ell\in(X/2,X]\) for
which \(h\ell\pm1\) is prime is
\[
 \ll {X\over(\log X)^2}\prod_{\substack{q\mid h\\q>2}}\!
                    \left(1+{1\over q-2}\right),
 \tag{3}
\]
with an absolute implied constant. One direct source for the uniformity
is Green–Tao's Theorem 1.1 with Fourier exponent 3, the two forms
\(t,ht\pm1\), and \(|\theta|\le1/(10X)\), where the real part of the
exponential sum is at least a constant times its value at zero.
The determinant is \(\pm1\), coefficients have size at most \(X\),
and admissibility holds because \(h\) is even. Direct calculation of the
local factors gives the displayed product, up to an absolute constant.
Its sum for \(h\le H\) is \(O(H)\), by expanding over squarefree divisors
and using \(\prod_{q>2}(1+1/[q(q-2)])<\infty\).
Thus \(h\le c_Q\log X\) removes at most half of the candidate primes
when \(c_Q>0\) is sufficiently small. This proves the claim since
\(r=N\ell\); with any \(h=o(\log X)\) the removed proportion tends to zero.
[Green–Tao, *Restriction theory of the Selberg sieve*, Theorem 1.1](https://arxiv.org/pdf/math/0405581)

## A primitive divisor outside the available digit periods

For every sufficiently large \(r\), Stewart's Theorem 1.1 supplies a
divisor of \(F_{2r}\) with
\[
 p>2r\exp\!\left(\frac{\log(2r)}{104\log\log(2r)}\right).
 \tag{4}
\]
This \(p\) has first rank \(2r\). Indeed reduction of
\(\Phi_{2r}(\alpha^2)\) at \(p\nmid 2r\) gives a root of exact order
\(2r\). This includes every large member of the supply progression and
of the sparse family. At the index where the square must pass, the
multiplier of this rank is **one**; on \(R/2<r\le R\), there is at most
one index with this rank primitive at an endpoint, and even the first
modulo-\(p\) multiplier period is unavailable. With
\(p^a\parallel W_{2r}\), the necessary condition is
\(\kappa_p(49(W_{2r}/p^a)^2)\ge2a\).
Stewart gives a size estimate and valuation bounds, with neither the
digits of this primitive cofactor nor the proportion of initial-rank
factors satisfying this inequality. A bound on the incidence of failing
initial-rank pairs and the other non-averaged ranks is still needed
for positive lower density of the complete square test.
[Stewart, Theorem 1.1](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/s11511-013-0105-y.pdf)

At \(r=7\), both \(29\) and \(32117\) are first-rank-14 primes, both
\(5\bmod24\) with valuation one, and both have zero carries at the first
five levels of the stripped square. Their complete carry counts are
seven and zero respectively. At indices \(3,9,27\) the entire square
passes. At \(81\) it fails: a certified 49-digit prime has demand two
and just one carry. These examples separate rank data and five low
carry bits from the actual test, and disprove extrapolation from the
first three positive powers of three. [Exact replay](verify.py)
