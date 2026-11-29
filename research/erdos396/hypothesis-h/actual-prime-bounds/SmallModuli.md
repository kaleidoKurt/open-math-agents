# One denominator for every cofactor class

For $g=1155=3\cdot5\cdot7\cdot11$, let $a$ be a positive integer congruent to $1\bmod 8$, let $z\equiv-1\bmod8$, and put $s=a(z^g+1)/8$. Every row $H_h=\Phi_{2h}$, $h\mid g,\ h>1$, has a single even level $k\ge2,\ k\varphi(h)\le g$, at which the quotient phase lies strictly in the upper half for **every** cofactor coprime to 8. The only nonunit row, $h=1$, has a separate negative cubic remainder. In particular, the top row of $g=1155$ works although its only available level has a **positive** remainder. Exponents $165$ and $195$ also work with denominator 8.

Write $X^g+1=H_h^k Q+R,\ \deg R<k\deg H_h$. For a moving prime $p\mid H_h(z)$, set $b=H_h(z)/p$. The exact expression whose fractional part tests the carry at $s+j$ is

$$
 \frac{s+j}{p^k}=\frac{ab^k Q(z)}8+\frac{b^k(aR(z)+8j)}{8H_h(z)^k}.
$$

For odd $h>1$, $H_h(-1)=\Phi_h(1)$ is the odd prime $h$ if $h$ is prime, or 1 when $h$ is squarefree with multiple prime factors. Thus $b$ is odd, $b^k\equiv 1\bmod8$ at every even level, and the baseline is simply $Q(-1)\bmod8$ divided by 8.

| $g$ | Rows $h>1$, in order | Even levels $k$ | $Q(-1)\bmod8$ |
|---|---|---|---|
| 165 | 3, 5, 11, 15, 33, 55, 165 | 12, 38, 12, 4, 4, 4, 2 | 6, 6, 7, 5, 6, 6, 6 |
| 195 | 3, 5, 13, 15, 39, 65, 195 | 36, 22, 14, 4, 4, 4, 2 | 6, 6, 5, 6, 6, 5, 6 |
| 1155 | 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155 | 70, 24, 22, 36, 4, 4, 34, 34, 6, 6, 4, 6, 4, 4, 2 | 6, 6, 6, 7, 6, 7, 7, 6, 7, 7, 7, 5, 6, 6, 7 |

The exact checker compares integer monic division to truncated inversion of $\prod_{e\mid h}(1+X^e)^{k\mu(h/e)}$ modulo 8. In detail, the series of $H_h^{-k}$ has coefficients $c_j$. With $n=g-k\varphi(h)$, the quotient evaluation at $z_0$ equals $\sum_{j=0}^n c_j z_0^{n-j}$, since $H_h$ is reciprocal and the terminal $+1$ does not contribute to the polynomial quotient. [Integer verifier](eight.py) · [Independent modular algorithm](quotients.py) · [Shared exact polynomial arithmetic](signs.py)

## How far the phase certifies actual primes

For each strict row put $d=\deg H_h,\ e=\deg R,\ \Delta=kd-e>0,\ c=|\operatorname{lc}R|$. Let $S$ be the sum of the absolute values of the coefficients of $R$ other than its leading one. For $z\ge\max(2,2kd,1+S,8(w+1))$, the conjugate-root bound gives $H_h(z)^k\ge(z-1)^{kd}\ge z^{kd}/2$, and $|R(z)|\le 2c z^e$. Since $e\ge1$, every $|j|\le w$ obeys

$$
 \frac{b^k |aR(z)+8j|}{H_h(z)^k}\le 6ac\, b^k z^{-\Delta}.
$$

Thus $7ac\, b^k\le z^\Delta$ suffices for a level-$k$ carry at every such shift. If also $b^2<H_h(z)$ and $p\nmid 2ag$, then $v_p(s)=1$: $p>b$, and $X^g+1$ has only simple roots modulo $p$. At an earlier shift $s-i,\ 1\le i\le w<p/2$, the usual first-level carry supplies a second copy for a squared window. For the exceptional $h=1$ row, $8\mid b$ makes the main phase integral, and the exact level-three remainder is $g(X+1)-\binom g2(X+1)^2$; it supplies a carry from its negative side for $b\ll_{a,g}z^{1/3}$.

**Effective top calculation.** For $g=h=1155,\ k=2$, the degrees of $H,Q,R$ are $480,195,959$; $Q(-1)=47$, and $R$ starts with $263X^{959}$. For every real $z\ge8$,

$$
                 178 < zR(z)/H(z)^2 <394 .
$$

If $P$ has degree $d_P$, the quantity $E_P=\sum_{i<d_P}|P_i|8^{i-d_P}$ bounds the absolute deviation of $P(z)/z^{d_P}$ from its leading coefficient. The checker proves $E_H<1/7$, $(263-E_R)/(1+E_H)^2>178$, and $(263+E_R)/(1-E_H)^2<394$ by rational arithmetic. For $z\ge8(w+1)$ we also have $8wz/H(z)^2<1$. Therefore **$400a b^2\le z$** ensures a simultaneous higher carry throughout $|j|\le w$ at every prime with $b=H(z)/p$. The baseline is $7/8$ and the perturbation is positive and less than $1/8$. For large $z$, any fixed constant $C<1/\sqrt{263a}$ works in $b\le C\sqrt z$ by the leading term. Other rows have degree at most 240.

## Which strict phases are possible?

For $M=3,4,8$ and $a$ a unit, integrality forces $z\equiv-1\bmod M$, since every unit squares to one and $g$ is odd. The raw cofactor in $H_1(z)=z+1$ is then divisible by $M$ at every prime $p\nmid M$, so a strict nonzero baseline at this row is impossible. Dividing the polynomial row by $M$ for bookkeeping leaves the same phase.

For a prime-power denominator $M$, at a level-two top row write $m=M/\gcd(c,M)$, $c'=c/\gcd(c,M)$, where $c=aQ(z_0)$. The baseline $cu^2/M\bmod1$ lies strictly in the upper half for **every** unit $u$ if and only if

$$
                  m\in\{3,4,8\},\qquad 2(c'\bmod m)>m .
$$

Reduction of units onto the effective modulus $m$ is surjective. For odd $m\ge5$, the unit squares have index two, since exactly $\pm1$ square to one modulo an odd prime power. A coset contained in the upper half would have to fill it, so the lower half would be the square subgroup since it contains 1. But it also contains 2 and hence all powers of 2 until the first one strictly between $m/2$ and $m$, a contradiction. For $m=2^r\ge16$, the unit $1+2^{r-2}$ has square $1+2^{r-1}$, pairing opposite halves after multiplication by an odd number. Effective modulus 1 or 2 cannot give a strict phase, and for 3, 4 and 8 every unit square is one.

There is a separate structural zero. For $h>1$ let $Y=X^h+1,\ m_0=g/h$. In

$$
 X^g+1=\sum_{j=1}^{m_0}(-1)^{j+1}\binom{m_0}{j}Y^j
$$

the terms $j\ge k$ are divisible by $H_h^k$ with quotient zero at $-1$, since $H_h(-1)\ne0$. The lower terms have degree less than $k\varphi(h)$ whenever $(k-1)h<k\varphi(h)$. This proves $Q(-1)=0$ in that range. For a prime row $h=q$, the vanishing holds for every $k<q$. The first two possible values, when the levels are allowed, are

$$
 Q_{g,q,q}(-1)=-\binom{m_0}{q-1},\qquad Q_{g,q,q+1}(-1)=q\binom{m_0}{q}.
$$

Here $Y/H_q=X+1$. With $Z=X+1$, the polynomial $H_q$ begins $Z^{q-1}-qZ^{q-2}+\cdots$, giving quotients 1 and $Z+q$ for $Z^{q-1}$ and $Z^q$ respectively. All lower powers make zero contribution in these two cases. Thus any $g$ with a prime factor $q$ satisfying $q(q-1)>g$ necessarily has a **unit** row with no strictly positive quotient phase at any allowed level modulo 8.

## Infinitely many hybrid examples

The example $g=1155$ generates infinitely many exponents for which every cofactor class is covered by either a strict even-level phase or a negative remainder at a zero baseline. To extend a seed $B$ multiply by a sufficiently large prime $q\equiv1\bmod 2^{3+\lfloor\log_2 k_{\max}\rfloor}$, where $k_{\max}$ is the largest assigned level. Such primes exist without a density theorem: taking even $A$ divisible by any finite exception list, a prime divisor of $A^{2^{r-1}}+1$ has $\operatorname{ord}_p(A)=2^r$.

For a new row $hq,\ h\mid B$, if $q\Delta>kd$, the exact division identities are

$$
 Q_{Bq,hq,k}(X)=H_h(X)^k Q_{B,h,k}(X^q),\qquad
 R_{Bq,hq,k}(X)=R_{B,h,k}(X^q).
$$

Indeed $H_h(X^q)=H_h(X)H_{hq}(X)$ and the proposed remainder has degree $q(kd-\Delta)<k(q-1)d$. At $-1$, strict even phases from unit rows persist. Baseline-zero negative remainders remain negative; the new row obtained from $h=1$ always has $Q(-1)=0$.

For old $h>1$, the binomial expansion above shows that $Q(-1)\bmod8$ depends only on $\binom{m_0}{j}\bmod8,\ j<k$. The imposed congruence on $q$ preserves those binomial coefficients on replacement of $m_0$ by $m_0q$: $v_2\binom{2^r}{j}=r-v_2(j)\ge3$ for the terms in question. The old strictly covered rows therefore stay covered. All fallback rows are at level three with $2d>h$. With $U=Y/H_h$, the remainder at this level is

$$
          m_0Y-\binom{m_0}{2}H_h^2(U^2\bmod H_h).
$$

The second term has greater degree than $Y$ and keeps its sign when $m_0$ increases. Choose $q$ large enough to retain $2(q-1)d>qh$ on the lifted fallback rows. The $h=1$ fallback remains valid by its explicit formula. This proves induction; a growing prime $q>B+1$ cannot itself have a strict nonzero phase at any permitted level, by the structural zero above.

The common seed remains a divisor of every constructed exponent. In a positive-coefficient width-two construction with successive constants $a,a+8$, $a\equiv1\bmod8$, these two positive coprime odd integers cannot both be perfect powers of the same odd exponent greater than one: even the two smallest positive odd powers $1,3^3$ differ by more than 8, and consecutive power gaps increase. Thus this single family does not supply independent exponents at adjacent sites. Nor does the strict phase alone approach balanced cofactor sizes: on the top row the error exponent starts at $\deg R/k\ge\varphi(g)^2/g>1$, leaving a genuine interval above the parameter scale. The claim concerns actual small complementary factors at these levels, with no assumption that the normalized row is prime.
