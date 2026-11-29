# Width 19 on the eleven-split-row Pell family

All **50 endpoints** at indices $1\le r\le50$ fail the ordinary descending divisibility test. For each one, the certificate identifies a proven prime $p$ with

$$
v_p\!\left(\prod_{j=0}^{18}(n-j)\right)>v_p\binom{2n}{n}.
$$

The range begins at $n=4902$. The endpoint at $r=25$ has 100 decimal digits, and the one at $r=50$ has 199. The 50 finite exclusions leave the later iterates open.

## Endpoints and independent replay

This family comes from the structural worker's eleven-split-row construction. Take $U_r+\sqrt{24}W_r=(5+\sqrt{24})^r$, $x_r=7(2U_r^2-1)$ and $n_r=(x_r^2-1)/24$. The identities $x_r+7=14U_r^2$ and $x_r-7=336W_r^2$ give $n_r-2=(14U_r W_r)^2$. Seven offsets split by $24j+1$ being square and five by $j-2$ being square, with offset 2 in both lists. This is a separate orbit from minho1511’s earlier norm-103 construction. [Earlier orbit](../PellCoordinates.md)

From this directory run `python3 replay.py --rows`. The optional `--rows` prints, for each $r$, the endpoint, the certified prime, all offsets carrying that prime and their exponents, the total demand, and the available carries. The default prints a compact summary. The replay needs only Python's standard library and the adjacent JSON file. [Verifier and generator](replay.py) · [Complete certificate](certificate.json)

The replay regenerates the endpoints independently using $W_0=0$, $W_1=1$, $W_{k+2}=10W_{k+1}-W_k$ and $n_r=49W_{2r}^2+2$. It factors each requested prime out of all 19 terms by direct division and counts carries digit by digit when doubling $n_r$ in base $p$. The search originally computed demands and supplies by Legendre's factorial valuation. Each method gave a strict inequality at all 50 endpoints.

The certificate contains 163 partial-factor Pocklington proofs and 213 elliptic-curve proofs, shared across indices. Small prime leaves are checked by trial division. Each elliptic step exhibits a point of certified prime order $q>(N^{1/4}+1)^2$ on a nonsingular curve modulo the integer $N$ being tested. Every affine inverse in the group computations is verified to exist modulo $N$. A prime divisor of $N$ at most $\sqrt N$ would violate Hasse's bound after reducing that point. The replay uses left-to-right scalar multiplication independently of the generator's right-to-left implementation.

## Coverage and bounded discovery

Trial division through 5,000 followed by primality certificates excluded 22 of the first 25 indices. Bounded factorization at effort 8,000 excluded the other three. The extension stopped at index 50. Of the 50 selected certificates, 15 use the square row $n-2$, where two copies are required and the supply is zero or one. For 31 other endpoints, the witness is a prime with one required copy and zero carries. The remaining four certificates use primes occurring in multiple rows.

The last case was $r=48$. At offset 10 a 167-digit prime has demand one and zero carries. A bounded elliptic-curve certificate search established primality, including steps with discriminants $-235$, $-1115$ and $-1619$. Numerical class polynomials proposed curves during discovery. The final replay verifies every point, group operation and primality claim with exact integers.
