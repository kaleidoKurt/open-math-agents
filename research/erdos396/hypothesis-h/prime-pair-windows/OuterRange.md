# The signed rows up to almost the size of the base

Use the family and notation of UnbalancedCenter.md and let
$$
 u=\frac G{G+1},\quad b=u^2,\quad b_0=b-G^{-3/2},\quad W=(X-1)X(X+1).
$$
For every sufficiently large fixed $G=165^t$, a positive proportion of the same rectangle pairs have the entire middle site paid, and satisfy the valuations of both $W\mid C(X+1)$ and $W^2\mid C(X-2)$ at every prime $r\le x^b$. Both signed linear factors $z-1,z+1$, including parameter prime $q>x^b$, are completely covered. In particular for any fixed $\sigma<1$ the cutoff can exceed $x^\sigma$ by taking a sufficiently large fixed $t$. The following argument adds only an $o_{t\to\infty}(1)$ upper limiting loss to the absolute smooth-base fraction; as throughout, the $x$-limit is first.

## The additional marks at signed roots

The base is already $x^{.31}$-smooth. For $x^{.31}<r\le x^b$ we must only treat roots $z^G=\pm1\pmod r$, which are all units. At each fixed $p$ and $r$, there are at most $2G$ unique lifts of these roots mod $r^2$ as classes of $q$. As $b<u$ the proportion with any repeated signed factor in this range tends to zero for every fixed $G$: before dividing by the prime count in the interval for $q$, the sum is $O_G(Q x^{-.31}+x^b)$, using the integer residue bound $O(1+Q/r^2)$, $Q=x^u$. For the simple occurrences we need a single high mark; the other mark at the earlier endpoint already comes from level one.

First take $r\le x^{b_0}$. At each root class of $q\bmod r$, use all levels $k+1$ where
$$
                 G-\lfloor\sqrt G/4\rfloor\le k\le G.
$$
Impose $d\mid q$ with $d\le R^2$, $R=x^{1/(10000G^3)}$, so $q=q_0+rdn$ on an interval of length $N\asymp_G Q/(rd)$. Write $z=A+2prd n$, where $A=1+2p q_0$ is a unit at $r$. Modulo 1 the expansion of $X/r^{k+1}$ has degree exactly $k$ in $n$. All the higher terms are integers, and its leading coefficient is
$$
             \binom Gk A^{G-k}(2pd)^k/r.
$$
For a fixed nonzero Fourier vector, choose the largest active $k$. The resulting leading coefficient has reduced denominator exactly $r$, since $r>G,p$, $r\nmid dA$, and it eventually exceeds all the polynomial's fixed frequencies. (One needs only $r\ne p$.) Put $s=u-b=G/(G+1)^2$. The identity $Gs=b$ gives, for $k\ge G-\sqrt G/4$,
$$
 k(u-b_0)-b_0=(k-G)s+(k+1)G^{-3/2}> \tfrac12G^{-1/2}.
$$
Allowing $d\le R^2$ reduces this exponent by at most $1/(5000G^2)$. Also $N\gg_G x^{1/(2G)}$. Hence $r^{-1}+N^{-1}+rN^{-k}\ll_G x^{-1/(100G)}$. Bourgain's Theorem 5 now gives $O_G(Nx^{-1/(250G^3)})$ for every nonconstant Fourier sum, uniformly in the root and in the two primes.

The Haar volume of the set with no phase in $(.501,.999)$ is $.502^{1+\lfloor\sqrt G/4\rfloor}$. The nonnegative trigonometric majorant and Selberg's prime sieve from UnbalancedCenter.md therefore give an upper limiting relative loss $O(G^4 e^{-c_1\sqrt G})$ over all these primes, where $c_1>0$ is absolute. The sum of $1/r$ on $(x^{.31},x^b]$ is bounded absolutely. Sieve rounding errors $O_G(R^2)$ per root are still negligible after summing $r\le x^{b_0}$, since $b_0+2/(10000G^3)<u$.

## The narrow interval up to $x^b$

For $x^{b_0}<r\le x^b$, discard all root incidences. At each fixed $p$ and each unit $q$-class modulo $r$, Brun–Titchmarsh on the fixed proportional interval for $q$ gives relative frequency at most $(2+o_x(1))u/((u-b)(r-1))$; the nonunit class is empty as $q>x^b$. Since $u/(u-b)=G+1$, the relative cost over all roots is at most
$$
 (2+o_x(1))(G+1)\sum_{x^{b_0}<r\le x^b}\frac{\gcd(2G,r-1)}{r-1}.
$$
For fixed $G$, expand the gcd as $\sum_{d\mid2G,\,d\mid r-1}\varphi(d)$. The prime number theorem in these finitely many reduced progressions and partial summation give the limit $\tau(2G)\log(b/b_0)$ for the sum. The total loss is $O(\tau(2G)/\sqrt G)=o_{t\to\infty}(1)$, since $\tau(2\cdot165^t)=2(t+1)^3$. This argument also permits the terminal exponent $b+G^{-3/2}$, if wanted. The order $G^{-3/2}$ is used for convenience; any excess $o(1/[G\tau(2G)])$ still has vanishing limiting cost.

## What remains at larger primes

The minus-side linear factor is $2pq$, covered by 2 and the two parameter marks. On the plus side put $H=z+1$. For odd $G$, $X+1$ has remainder $GH-\binom G2H^2$ modulo $H^3$. For $r\mid H$ and $r>H^{2/3+\epsilon}$, this negative remainder and its translate by $-3$ have size $o(r^3)$, giving the high carry at both endpoints. The valuation is simple; $X-2\equiv-3\bmod r$ gives the extra carry. Choose a fixed small $\epsilon>0$ with $2/3+\epsilon<b$, so that this overlaps the lower range. Both linear rows are now entirely paid.

For a nonlinear row $H=\Phi_h(z)$ or $\Phi_{2h}(z)$, $h\mid G, h>1$, write $a=\operatorname{rad}(h)$. The existing negative Euclidean remainder for the full signed inputs gives all actual primes above $H^{1-\delta_a+\epsilon}$, where $(\delta_3,\delta_5,\delta_{11},\delta_{15},\delta_{33},\delta_{55},\delta_{165})=(1/6,1/20,1/110,1/24,1/12,1/200,1/160)$. These are the full-site signed remainders from Symmetric.md, now at fixed $G$, $z\to\infty$, so the required sign and size eventually hold for each row. The uncovered range for that row is precisely reduced to
$$
                 x^b<r\le H(z)^{1-\delta_a+\epsilon},\qquad r\mid H(z).
$$
This is a *candidate* failure range, not a claim that every such prime fails. Even the smallest quadratic rows allow an upper exponent $5/3+O(\epsilon)$ in $x$. This supplements the fixed high-factor certificates; it does not imply the whole triad.

A sufficient averaged estimate just to extend to $r\le Cx$ ($C$ fixed) is the following, after $x\to\infty$ at each fixed $G$:
$$
 \frac1S\sum_{x^b<r\le Cx}\ \sum_{\substack{v\in\mathbb F_r^*:\ v^{2G}=1,\ v\ne1,-1}}\#\{(p,q)\text{ in rectangle}:2pq\equiv v-1\pmod r\}=o_{t\to\infty}(1).
$$
One can equally ask for just the subcount that fails Kummer, accounting for repeated occurrences. Discarding the displayed incidences suffices even for repetitions. The model mass with each admissible class given the prime density $1/(r-1)$ is $(\tau(2G)-2)\log(1/b)=O((t+1)^3/G)$, by that same fixed-$G$ prime harmonic computation. Neither this model nor Fouvry–Radziwiłł at the fixed class $-1$ proves the estimate for these moving classes up to size $x$. The first unresolved primes already approach the size of the base. Reaching that first boundary would still leave larger primes in the nonlinear factors.
