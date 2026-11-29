# Odd exponents with a negative remainder in every cyclotomic row

The smallest odd squarefree exponent with this property is $g=165$. The exponent $195$ also works. Every qualifying prime is tested against its own row, and the result allows growing cofactors. Each seed generates infinitely many further exponents by adjoining large primes, although this construction retains the seed's prime divisors.

## Finite signs and effective bounds

For $h\mid g$ write $H_h=\Phi_{2h}$, $d_h=\deg H_h$, and let $R$ be the monic-division remainder of $X^g+1$ modulo $H_h^k$. In the table $c=-\operatorname{lc}(R)>0,\ \Delta=kd_h-\deg R$.

| $g$ | $h$ in increasing order | $k$ | $\Delta$ | $c$ |
|---|---|---|---|---|
| 165 | 1, 3, 5, 11, 15, 33, 55, 165 | 3, 3, 3, 3, 3, 3, 3, 2 | 1, 1, 2, 8, 1, 5, 10, 1 | 13530, 4455, 528, 105, 990, 30, 3, 1 |
| 195 | 1, 3, 5, 13, 15, 39, 65, 195 | 3, 3, 3, 3, 3, 3, 3, 2 | 1, 1, 2, 10, 1, 7, 14, 1 | 18915, 6240, 741, 105, 1404, 30, 3, 4 |

Only $g=105$ below 165 meets $2\varphi(2g)\le g$ among odd squarefree integers. Its top row permits only level two, with positive leading remainder $3X^{95}$. The verifier checks that range exhaustively. For the two successful exponents it verifies each sign twice, first by exact monic long division, then by expanding the reciprocal series using $\prod_{e\mid h}(1+X^e)^{-k\mu(h/e)}$. A reciprocal row has monic constant term one. Reversing the polynomial division shows that the first nonzero coefficient after index $g-kd_h$ in $(1+X^g)/H_h(X)^k$ is the leading remainder coefficient. The companion drop is its index minus $g-kd_h$. The code includes the $X^g$ correction. [Exact arithmetic replay](signs.py)

For every tabulated row and every real $z\ge8$ the replay certifies

$$
 0<-\frac{R(z)}{H_h(z)^k}<\frac{2c}{z^\Delta},
 \qquad H_h(z)^k>z^{2\Delta}.
$$

The respective sign polynomials $-R,\ 2cH_h^k+X^\Delta R,\ H_h^k-X^{2\Delta}$ have nonnegative coefficients and positive constant term after replacing $X$ by $8+X$. Also $H_h(z)>0$ for $z>1$ by its conjugate-pair factors (or $H_1(z)=z+1$).

Fix positive integer $a$, nonnegative integer $w$, integer $z\ge8+w$, and put $s=a(z^g+1)$. Let $p$ be a prime divisor of $H_h(z)$ and $b=H_h(z)/p$. If

$$
                         8ac\,b^k\le z^\Delta ,
$$

then every $s+j,\ |j|\le w,\ s+j\ge0$, has a base-$p$ carry at level $k$. Indeed $-R(8+X)$ is a nonconstant integer polynomial with the sign certificate just given, so $-R(z)>w$. If $Q$ is the quotient, the exact identity is

$$
\frac{s+j}{p^k}=a b^k Q(z)+\frac{b^k(aR(z)+j)}{H_h(z)^k}.
$$

The final term is strictly negative and has magnitude less than $4ac b^k/z^\Delta\le1/2$. Thus the fractional part exceeds $1/2$. The second sign inequality above yields $b^2<H_h(z)$, so $p>b$ and $p$ divides its row exactly once. If $p\nmid ag$, the polynomial $X^g+1$ has simple roots modulo $p$ and hence $v_p(s)=1$. When also $p>2w$, shifting to $s-i,\ 1\le i\le w$, gives another carry at level one since $(s-i)\bmod p=p-i$. This pays the square of the one site's $p$-part at the earlier endpoint and its ordinary $p$-part at the site or a bounded later endpoint. Actual prime divisors of composite row values are included.

For a fixed $a,w$ one can also take any asymptotic cofactor constant strictly smaller than $(2ac)^{-1/k}$ in $b\le C z^{\Delta/k}$, since $-R/H_h^k\sim c z^{-\Delta}$ and $\deg R\ge1$. In the top row of $g=165$, cofactors may thus approach $\sqrt{z/(2a)}$ from a fixed relative margin. Its other rows have degree at most $40$. In particular every prime divisor $p$ of $s$ exceeding

$$
 \max\bigl(a,165,2w,(z+1)^{40},\, H_{165}(z)\sqrt{8a/z}\bigr)
$$

obeys the effective carry result. The table's worst cofactor growth exponent over all rows is $1/3$, whereas several rows admit substantially larger powers. Prime divisors with larger complementary factors can still fail.

## An infinite multiplicative extension

Call a seed $B$ admissible here if every $h\mid B$ has a chosen $k_h\in\{2,3\}$ satisfying $k_h d_h\le B$ and giving strictly negative leading remainder, and if $2d_h>h$ for the rows assigned $k_h=3$. Both finite seeds qualify.

**Theorem.** If $B$ qualifies, so does $Bq$ for every sufficiently large prime $q\nmid2B$. Give both $h$ and $hq$ the old level $k_h$. It suffices to take $q> \max_{h\mid B} k_h d_h$ and $q(2d_h-h)>2d_h$ at every row of level three.

For the old rows at level two, $X^{Bq}+1\equiv q(X^B+1)\pmod{H_h^2}$, since $q$ is odd and $H_h\mid X^B+1$. For the rows at level three write $Y=X^h+1=H_h U,\ m=B/h$. The remainder modulo $H_h^3$ is

$$
          mY-\binom{m}{2}H_h^2\, (U^2\bmod H_h).
$$

Here $m\ge3$ because $3d_h\le B$ and $2d_h>h$. The second term is nonzero since $Y$ has only simple roots. Its degree is at least $2d_h>h=\deg Y$. The leading sign is therefore independent of the odd $m\ge3$, proving persistence on replacing $m$ by $mq$.

For the new row use $\Phi_{2hq}(X)=H_h(X^q)/H_h(X)$. Writing $k=k_h,\ d=d_h$, this gives

$$
 \frac{1}{\Phi_{2hq}(X)^k}
   =H_h(X)^k\,\frac{1}{H_h(X^q)^k}.
$$

If $q>kd$, successive terms of the second series occupy disjoint coefficient blocks $qn+[0,kd]$ after multiplication. The new cutoff is $Bq-k(q-1)d=q(B-kd)+kd$. The first nonzero coefficient beyond it lies at the start of the first block with $n>B-kd$ and has exactly the seed's sign, because $H_h(0)=1$. The seed's first nonzero coefficient is at index $<B$, so the numerator correction at $Bq$ does not interfere. To see this, the seed remainder is nonzero and divisible by the positive-degree $H_h$, giving $\deg R\ge1$. The new drop is precisely $q\Delta-kd$, and the new degree condition holds. The stated bound on $q$ preserves $2\deg H_{hq}>hq$ on the level-three rows, completing the induction. For example $165\cdot163=26895$ qualifies. The lifting changes the limiting prime threshold exponent $d-\Delta/k$ to $q(d-\Delta/k)$ on a lifted row, preserving its ratio to the ambient exponent.

## What disjoint exponents would still require

In the positive-coefficient $M=1$ construction consecutive constants $a,a+1$ would satisfy $C=a B_1^{g_1}=(a+1) B_2^{g_2}$. Thus $(a+1)/a$ is a rational $\gcd(g_1,g_2)$-th power. Since $a$ and $a+1$ are coprime, a common exponent $>1$ would make them consecutive positive perfect powers of that exponent, which is impossible. The infinite extensions above preserve their base prime divisors; the two seeds themselves share 3 and 5.

For another odd squarefree exponent $g$ coprime to 165, even eligibility of the top row forces at least 21 distinct primes and $g\ge6986569587713692196221521658581079$. Coprimality to 195 requires at least 19 primes and $g\ge684780809459681670142625687161$. For each fixed factor count the product of the smallest allowed primes minimizes both $g$ and $\varphi(g)/g$, so the finite products in the checker certify these cutoffs. For any pair of odd coprime exponents meeting the top degree bound the combined totient ratio is strictly less than $1/4$. The first 21 odd primes (up to 79) give the first odd primorial below that ratio, hence the product of any eligible pair is at least $1608822383670336453949542277065$. This is a size obstruction, not a proof that disjoint sign-good exponents cannot exist.

There is also a direct obstruction to automatically paying every divisor on the symmetric two-site variant $(z^g-1)/2,(z^g+1)/2$. Put $z=2p+1$ for any sufficiently large prime $p$. The first site has the exact base-$p$ expansion $\sum_{j=1}^g\binom gj2^{j-1}p^j$, all digits less than $p/2$. It has valuation one at $p$ and zero carries, as does its successor for the carry count. This proves a genuine failure at the earlier site and at the ordinary two-site common endpoint on those parameters.

In fact every fixed progression of $z$ admitting odd parameters contains infinitely many such failures. Fix an odd representative $z_0$ and enlarge the modulus $V$ to include $2$. Some unit class $r\bmod V$ contains infinitely many primes, just by finite pigeonhole. Choose $c>0$ with $cr\equiv z_0-1\bmod V$; it is even. Along $z=1+cp$ for primes in this class the same expansion has fixed positive digits $\binom gj c^j/2$. For sufficiently large $p$ the first valuation is exactly one and both carry counts vanish. In particular the linear row has the fixed cofactor $c$ in $z-1=cp$, so this failure cannot be excluded by requiring that this cofactor grow slowly.

Even a full supply of disjoint favorable exponents would leave a specific middle range. On the top row $h=g$, for every permitted $k$ the nonzero remainder is divisible by $H_g$. Hence the prime exponent where the absolute small-error estimate starts satisfies

$$
 d-\Delta/k=\deg R/k\ \ge\ d/k\ \ge\ d^2/g
 =\prod_{p\mid g}\frac{(p-1)^2}{p}>1,\qquad d=\varphi(g).
$$

The strict inequality holds for each odd prime individually. Thus even the best sign at any permitted level cannot make the absolute-error range meet a lower cutoff $p\le z$. This does not preclude carries after the error has wrapped around the unit circle, nor does it assert the existence of an actual deficient prime in every such interval.
