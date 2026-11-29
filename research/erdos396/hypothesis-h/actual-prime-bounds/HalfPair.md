# The two sides of an odd power and the binary window

Write $C(x)=\binom{2x}{x}$ and put $G=165^t,\ z=1+2^n,\ Z=z^G$ for positive integers $t,n$. The divided pair consists of $s_-=(Z-1)/2,\ s_+=(Z+1)/2$. The undivided triple is $Z-1,Z,Z+1$. For the product $W$ of either window, the ordinary test is $W\mid C(\text{last site})$ and the square test is $W^2\mid C(\text{first site}-1)$. A prime passes a test when its valuation on the right covers its valuation on the left. For every $t\ge2$ the table gives a polynomial remainder with the required sign for each nontrivial cyclotomic support on both sides, allowing either denominator $1$ or $2$. At $t=1$ the divided minus side has an explicit failing sign pattern. The estimates below leave genuine moving prime factors unaccounted for.

## A uniform finite certificate for all $t\ge2$

For $h>1$ dividing $G$ set $d=\operatorname{rad}(h), r=h/d, m=G/h$ and $Y=z^r$. The plus row is $H(Y)=\Phi_{2d}(Y)=\Phi_{2h}(z)$. Its numerator in $Y$ is $Y^{dm}+1$. Write its division by $H^k$ as $QH^k+R$, with $e=\deg R$. The minus row is $\Phi_d(Y)=H(-Y)$, since $d$ is odd and $\varphi(d)$ even. Its quotient and remainder are $-Q(-Y)$ and $-R(-Y)$. As $Y$ is odd and $H(1)$ odd, every odd prime $p$ in the row has an odd raw cofactor $b=H(\pm Y)/p$, and the baseline for the divided site is $Q(1)/2\bmod1$ for both signs. With an even quotient we need a negative error, and with an odd quotient a positive error. Odd $e$ makes the plus and minus errors have the same leading sign.

The following table works for **every** allowed $m\ge (165/d)^2$. The powers $k$ all satisfy $k\varphi(d)\le dm$. Each remainder has degree $e=k\varphi(d)-1$.

| $d$ | restriction | $k$ | $e$ | leading sign | $Q(1)\bmod2$ |
|---:|---|---:|---:|:---:|:---:|
|3|all|5|9|−|0|
|5|all|9|35|−|0|
|11|all|13|129|−|0|
|15|all|17|135|−|0|
|33|all|5|99|−|0|
|55|$m=1,3\bmod8$|5|199|−|0|
|55|$m=5,7\bmod8$|6|239|+|1|
|165|all|2|159|−|0|

For the **undivided** sites the baseline is always integral. Use $k=5$ for all radical-55 rows; its leading sign is negative for every $m\ge9$, regardless of parity. All other rows already have negative leading signs.

For reproducibility, set $A=X^d+1$ and $C_j=A^j\bmod H^k$. The polynomial remainder is exactly

$$
  R=\sum_{j=1}^{k-1}(-1)^{j+1}\binom mj C_j.
$$

The terms $j\ge k$ are multiples of $H^k$. Since $H(1)$ is odd and $1^{dm}+1$ is even, the quotient parity equals $R(1)\bmod 2$. The checker uses integer long division to form the $C_j$ at degrees at most $d(k-1)$. For $m_0=(165/d)^2$, it writes the coefficient of the highest possible power of $X$ as $\sum_j c_j\binom mj$, then computes the coefficient list in the basis $\binom{m-m_0}{\ell}$ by Vandermonde. The constant is strictly of the tabulated sign and every other coefficient has that same weak sign. This proves the sign throughout the unbounded range of $m$. For radical 55 the leading coefficients are $-1905\binom m4$ and $21470\binom m5$ respectively. Their quotient parities are $\binom m4,\binom m5\bmod2$; these agree for odd $m$ and equal the bit at 4. For the other rows all the parity coefficients are zero. [Exact standard-library certificate](supports.py)

With $t=1,h=55$ the only permissible levels are 2, 3, 4. The minus quotients at $+1$ are $0,0,122$; the remainders have degrees $55,110,159$ and leading coefficients $3,3,68$. All three phases approach an integer from above for fixed small cofactor. This is a failure of the proposed certificate at this row. It does not assert that a moving prime with that cofactor actually exists.

At $h=1$, the minus row $z-1=2^n$ has no odd divisors. The plus row is $z+1$; at an odd prime its raw cofactor is even, so its divided-site baseline is integral. Its cubic remainder
$$
             G(z+1)-\binom G2(z+1)^2
$$
is negative for large $z$.

**How large the cofactor may be.** All polynomial degrees and menus after radical reduction are fixed. Every remainder coefficient is $O(G^{16})$, by its displayed binomial expression, and each nonzero leading coefficient has magnitude at least one. Thus for $n\ge G$, $Y\ge z\ge2^G$, so the leading sign is uniform for all $h$ as $t\to\infty$. For any fixed $\epsilon>0$, if $b\le Y^{(1-\epsilon)/k}$ and $p\nmid 2G$, then $b^k R/H^k=O(G^{16}Y^{-\epsilon})=o(1)$. This is sufficient for the higher carry at the corresponding divided or undivided site and throughout any fixed bounded shifts, since the signed remainder dominates any fixed additive endpoint correction. We take $0<\epsilon<1$ when asserting growth. For these rows $b^2<H$ eventually, so $p$ divides its row only once. Outside $2G$, the cyclotomic factors do not share roots modulo $p$, by separability of $z^G\pm1$. At an earlier endpoint an additional level-one carry holds when $p$ is larger than twice the window width. These conclusions do not cover arbitrary large complementary factors.

## Binary calculation

For $n\ge G$, the binary blocks $\binom Gj2^{nj-1}$, $1\le j\le G$, in $s_-$ do not overlap. Write $P_G=\sum_{j=1}^G s_2(\binom Gj)$, where $s_2$ counts binary ones. Then

$$
 v_2(s_-)=n-1,\quad s_2(s_-)=P_G,\quad s_2(s_+)=P_G+1,\quad
 s_2(s_--1)=P_G+n-2 .
$$

The ordinary divided pair at $s_+$ passes 2 iff $n\le P_G+2$, and its squared rising window at $s_--1$ iff $n\le P_G$. For the undivided triple $v_2((Z-1)Z(Z+1))=n+1$, $s_2(Z+1)=P_G+1$, and $s_2(Z-2)=P_G+n-1$. Its ordinary and squared conditions at 2 are exactly $n\le P_G$ and $n\le P_G-3$, respectively.

For fixed $t$, all four local tests eventually fail as $n\to\infty$. When $t$ varies, there is a whole interval of admissible exponents. For $1\le j<G$, the odd integer $G/\gcd(G,j)>1$ divides $\binom Gj$ by $j\binom Gj=G\binom{G-1}{j-1}$. Each such coefficient has at least two binary ones. Hence $P_G\ge2G-1$, and all four conditions hold on $G\le n\le 2G-5$.

## Arbitrarily smooth middle base and every fixed prime on the same sequence

Fix any $u>0$ and any finite prime bound $B\ge11$. Choose a fixed odd squarefree $D$ with $\varphi(D)/D<1/u$, possible by Euler's divergent sum over primes. Take a fixed positive even $V$ divisible by $4,D$ and each $p-1$ for odd $p\le B$. Set $n=Vk$. Thus $z\equiv2\bmod p$ for all these primes. In particular none divides the middle base, and at $p=5$, $Z\equiv 2^G=\pm2\bmod5$, so 5 divides none of the sites.

For an odd $p\le B,\ p\ne5$, put $s_0=v_p(2^V-1)+v_p(G)$, and write $Z_k=(1+2^{Vk})^G$. For distinct nonnegative $k,l$, odd-prime LTE applied first to $2^{Vk}-2^{Vl}$, then to the two $G$-th powers of units, gives

$$
               v_p(Z_k-Z_l)=s_0+v_p(k-l).
$$

Consequently, modulo $p^{s_0+b}$, the $p^b$ residue classes of $k\bmod p^b$ give all lifts of $Z_0=2^G\bmod p^{s_0}$. Choose a negative odd representative $r$ of that residue with $2p^{s_0}\le |r|\le5p^{s_0}$; such a representative exists by stepping down by $p^{s_0}$. Force $Z_k\equiv r\bmod p^{2s_0+9}$ by choosing $k\bmod p^{s_0+9}$. If an outer site hits $p$, the product valuation $v$ equals $v_p(r-1)$ or $v_p(r+1)$, at most $s_0+2$; division by 2 has no effect. No odd $p$ hits both outer sites. For every level $s_0+4\le j\le2s_0+9$, all four relevant binomial endpoints
$$
                 Z+1,\quad Z-2,\quad (Z+1)/2,\quad (Z-3)/2
$$
have small negative representatives modulo $p^j$ of size $<p^j/2$, using the odd choice of $r$ for the halves. Hence they all have at least $s_0+6$ upper carries. The squared starts $Z-2,(Z-3)/2$ also have at least $v-1$ of the first $v$ carries: their residues arise from one of $-1,-2,-3$ at these levels, and $p^j\ge9$ for $j\ge2$. The low and high ranges are disjoint and suffice to pay $2v$. The high range alone suffices for both ordinary endpoints.

The local choices on $k$ combine by CRT with modulus $O_{B,V}(33^t)$: only 3 and 11 among the active primes can divide $G$; 5 was already absent. Since $33^t=o(165^t)$, for every sufficiently large $t$ there is $n=Vk$ in $[G,2G-5]$ realizing the conditions. Thus **both ordinary and both square tests pass every $p\le B$**, while the cofactor bounds above hold at the same parameters.

For this choice $z=(2^{n/D})^D+1$. At any prime $p\nmid D$, its full prime power in $z$ is bounded by a single cyclotomic factor of degree at most $\varphi(D)$, so $p^{v_p(z)}\le(2^{n/D}+1)^{\varphi(D)}\le z^{1/u}$ eventually. For each fixed odd $p\mid D$, LTE applied to $2^{2n}-1$ shows $v_p(z)\le O_p(1)+\log_p(2n)$, giving the same conclusion. This proves arbitrarily strong power-smoothness of the middle **base** on the actual same sequence.

A separate finite replay takes $t=64,V=660,D=165$, constructs a specific $n$ in the required interval by digit lifting and CRT, and checks all primes through 11 without expanding $2^n$. At $p=3,7,11$ the product valuations are $65,1,65$; the verified lower bounds on carries at the undivided squared start are $138,10,140$, and at the divided squared start $140,11,140$. Prime 5 divides none of the sites; 2 passes by the binary formula. The exact $n$ and ordinary endpoint checks are printed by the script. It also checks the inequalities giving square-root power-smoothness of $z$ in this example. [Constructive CRT and endpoint replay](local_demo.py)

There is still an explicit middle requirement. For any odd $p\mid z$, write $z=p^e b$ with $p\nmid b$. Then $v_p(Z)=eG$ and the higher carries at $Z$ are exactly the carries of $b^G$. At the ordinary common endpoint $Z+1$ no carry changes, since every residue of $Z$ is a multiple of $p$ and shifting by one neither reaches the next multiple nor crosses the half threshold. Thus the necessary and sufficient middle test there is
$$
                       v_p\binom{2b^G}{b^G}\ \ge eG .
$$
For $p\ge5$ the squared start $Z-2$ has an additional $eG$ low carries and the same higher carries. The construction has excluded 3 from $z$. Size control ensures many available levels but does not ensure that enough of them carry. The incompletely covered cofactor ranges of the outer rows are a second open condition. No full three-site divisibility conclusion follows here.
