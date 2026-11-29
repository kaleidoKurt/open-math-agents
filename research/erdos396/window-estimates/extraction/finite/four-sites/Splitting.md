# A simultaneous quadratic splitting for the four consecutive sites

Let $m=(a^2-109)/12$, $N=(m^2-73)/24$ and $C(n)=\binom{2n}{n}$. The four sites are $N,N+1,N+2,N+3$. On each of four explicit progressions of the new parameter $T$, every sufficiently large parameter passes every local self-divisibility test at $p>(a+13)/2$. On each progression a relative lower dyadic proportion greater than $0.88264$ also passes every prime up to $T$. The interval $T<p\le(a+13)/2$ still contains genuine failures. There is also a fully certified four-site example on one of the progressions.

## Solving the rational splitting equation

For $D=73$, consider $(At^2+C)^2-D$. A rational quadratic splitting must consist of two factors exchanged by $t\mapsto-t$. An even factorization would factor $(As+C)^2-D$ over $\mathbb Q$, and a rational linear factor would give $At^2+C=\pm\sqrt D$. Write the exchanged factors as $At^2\pm st+v$. Matching coefficients gives $v^2=C^2-D$ and $s^2=2A(v-C)$. Put $R=C-v$, so $C=(R+D/R)/2$ and $s^2=-2AR$. For the two shifts $C_\pm=B\pm6$, we need $R_+/R_-$ to be a rational square. Write $R_+=qr$, $R_-=r/q$. The exact remaining condition is

$$
(q-q^{-1})(r-73/r)=24 .
$$

The discriminant of the quadratic for $r$ gives $v_1^2=73q^4-2q^2+73$. Substituting $u=(q-1)/(q+1)$ gives $w^2=9u^4+55u^2+9$. The point $(u,w)=(4/5,173/25)$ gives $q=9$ and $r=10$ or $-73/10$. Of these orientations, $180a=7093-T^2$ has no integer values for rational $T$ because $T^2$ would be an integer congruent to 3 modulo 5. The other gives the positive family

$$
a=(73T^2-7093)/180.
$$

There are infinitely many rational solutions to the splitting equation. Map $(u,w)$ to $(X,Y)=(9u^2,9uw)$ on $Y^2=X^3+55X^2+81X$. The displayed point has $X=144/25$, $Y=6228/125$. The transformation $(X',Y')=(9X+165,27Y)$ gives an integral short Weierstrass equation. Its $X'$ is nonintegral, so the point has infinite order by Nagell–Lutz. Every nonzero double away from the finite exclusions has $X(2P)=((X(P)^2-81)/(2Y(P)))^2$ and lifts back to rational $u,w$. This rank argument supplies rational splittings. The integral realization below uses the one explicit solution.

## The four integral factors

In order, put

$$
F_1,F_2=73T^2\mp1314T+5813,\qquad
F_3,F_4=73T^2\mp146T-8027 .
$$

Their products are $F_1F_2=180^2((a+6)^2-73)$ and $F_3F_4=180^2((a-6)^2-73)$. The two original factors $m+6\pm a$ equal $((a\pm6)^2-73)/12$. Imposing $a\equiv23\pmod{288}$ amounts to $73T^2\equiv11233\pmod{51840}$. There are sixteen residue classes. Four suffice without any extra CRT restrictions.

| $T\bmod51840$ | Fixed divisors of $F_1,F_2,F_3,F_4$ |
|---:|---|
| 12709 | 900, 6912, 2916, 800 |
| 13211 | 13824, 900, 800, 2916 |
| 38629 | 900, 13824, 2916, 800 |
| 39131 | 6912, 900, 800, 2916 |

For a quadratic on an integer progression its fixed divisor is the gcd of its first three values, by the finite difference identity. Since each $F_i=180a+O(\sqrt a)$, every prime in the residual pair is at most $(9/40+o(1))a$.

Of the older factors, $m-1,m\pm5,m+7$ are products of the eight even integers $a\pm5,a\pm7,a\pm11,a\pm13$ in pairs, divided by 12. Their prime divisors are at most $(a+13)/2$ when $a$ is large. It remains to check $m+1$ at site $d=1$ and $m-7$ at $d=49$. For $p>(a+13)/2$ both have valuation at most one since $p^2>m+1$. Also $p>3$, $p^2\equiv1\bmod24$ and $m\equiv11\bmod24$. When $p\mid m+1$, put $l=(m+1)/p$. Then $l^2\equiv0\bmod24$ and

$$
\frac{m^2-1}{24p^2}=\frac{l^2}{24}-\frac{m+1}{12p^2}.
$$

The correction is strictly between zero and one half. When $p\mid m-7$, put $l=(m-7)/p$. Then $l^2\equiv16\bmod24$ and

$$
\frac{m^2-49}{24p^2}=\frac{l^2}{24}+\frac{7(m-7)}{12p^2}.
$$

The positive correction is below $1/3$ since $p^2>7(m-7)/4$. Both displayed expressions have fractional part exceeding $1/2$. This supplies a Kummer carry at level two.

## A four-site certificate and an actual middle-range failure

The sixteen positive least residue representatives are a finite set naturally selected by the integral congruence. At $T=13211$, $a=70781783$ and $N=7262936709022044604651069048$. Writing $W=N(N+1)(N+2)(N+3)$ gives

$$
(N+i)\mid C(N+i)\quad(0\le i\le3),\qquad W\mid C(N+3),\qquad W^2\mid C(N-1).
$$

At $T=12709$, $a=65504759$ and $N=5327429102447158884549366812$. The prime $14740889$ divides $N$ and the prime $10917461$ divides $N+2$. In both cases doubling the corresponding site has no carry at that prime. Both primes lie strictly between $T$ and $(a+13)/2$. [Standard-library verifier](./verify.py)

The positive proportion through $T$ is proved in [CarryBudget.md](./CarryBudget.md). The known positive-proportion conclusion for the original parameter $a$ alone would give no density estimate on the quadratic subsequence. These calculations leave the full four-site infinitude problem and width nineteen open.
