# Negative remainders at primitive roots of unity

Let $h>1$ be odd and squarefree, let $h\mid g$ with $g$ odd, and put $H=\Phi_{2h}$, $d=\varphi(h)$. A digit in base $H$ means a polynomial of degree less than $d$ in the unique expansion of an integer polynomial in powers of the monic polynomial $H$.

**Theorem.** There is an integer $j\ge1$ such that, for every sufficiently large odd integer $q$, the remainder of $X^{gq}+1$ upon division by $H^{j+1}$ has degree exactly $(j+1)d-1$ and negative leading coefficient. Infinitely many distinct choices of $j$ have this property. At each such level the remainder of $X^{gq}-1$ modulo $\Phi_h^{j+1}$ has the same degree and leading coefficient. The bound on $q$ may depend on $j$.

## The sign of the highest digit

Write $X^g+1=HS$. At a root $\zeta$ of $H$ we have
$$
 S(\zeta)=-\frac{g}{\zeta H'(\zeta)} .
$$
For any integer $m$, put $T_m=\sum_{H(\zeta)=0}S(\zeta)^m/H'(\zeta)$. This is well-defined because these roots are simple and $S$ is invertible modulo $H$. Lagrange interpolation identifies $T_m$ as the coefficient of $X^{d-1}$ in $S^m\bmod H$, interpreting negative powers in the quotient field $\mathbb Q[X]/(H)$.

The polynomial $H$ is reciprocal and $d$ is even. On the unit circle write $H(e^{i\theta})=e^{id\theta/2}u(\theta)$ with $u$ real. At a zero, $i\zeta H'(\zeta)=\zeta^{d/2}u'(\theta)$. Thus the phase of $S(\zeta)$ is $\pm i\zeta^{-d/2}$. This is a $4h$-th root of unity and is never real, since $\zeta^d$ has odd order. In particular all the phases of $-S(\zeta)$ differ from one.

Consider the real sequence $a_m=(-1)^{m+1}T_m$. Group its terms by the absolute values $r=|S(\zeta)|$. This expresses $a_m$ as a sum of terms $r^m b_r(m)$, where each $b_r$ is real and periodic of period dividing $4h$. Each $b_r$ has mean zero by the phase calculation. At least one group is nonzero, since $T_{-1}=-\sum\zeta/g=-\mu(2h)/g\ne0$. The nonzero group of largest radius takes a strictly negative value in some residue class. Along that class, for all sufficiently large positive $m$, its contribution dominates every smaller radius. This gives infinitely many $j$ with $a_j<0$.

For fixed $j$ and odd $q>j$, expand
$$
 X^{gq}+1=(HS-1)^q+1
    =\sum_{i=1}^q(-1)^{i+1}\binom qi H^iS^i .
$$
The coefficient of $X^{(j+1)d-1}$ in the remainder modulo $H^{j+1}$ is a polynomial in $q$ of degree at most $j$. The $i=j$ term gives its leading coefficient $a_j/j!$. Every $i<j$ term has lower degree in $q$, and the terms with $i>j$ vanish. For each $j$ found above the coefficient is eventually negative. Finally $\Phi_h(X)=H(-X)$, and the remainder for $X^{gq}-1$ is the negative of the previous remainder evaluated at $-X$. Its degree is odd, which proves the assertion about its leading coefficient.

For $h=1$, the expansion in $H=X+1$ gives the quadratic term $-\binom{gq}{2}H^2$ whenever $gq\ge3$. The reflected polynomial $X^{gq}-1$ has a different behavior at $X-1$. Along $z=1+bp$ with fixed positive $b$ and increasing primes $p$, all the nonzero base-$p$ digits of $z^{gq}-1$ are positive fixed integers. They yield zero carries eventually.

## Extending an entire set of positive-sign sites

Suppose $g$ is odd and squarefree. Assume that for every $h\mid g$ there is a level $k_h\ge2$ where $R_h=(X^g+1)\bmod\Phi_{2h}^{k_h}$ has negative leading coefficient. Then for every sufficiently large prime $q\nmid2g$, the exponent $gq$ has this same property at every one of its divisors.

The old divisors $h\mid g$ are covered by the theorem and the explicit linear expansion. For a new divisor $hq$, put $H=\Phi_{2h}$, $k=k_h$, $d=\deg H$, $\Delta=kd-\deg R_h>0$. The cyclotomic identity $\Phi_{2hq}(X)=H(X^q)/H(X)$ and the old division give
$$
 X^{gq}+1=Q_h(X^q)H(X)^k\Phi_{2hq}(X)^k+R_h(X^q).
$$
If $q\Delta>kd$, the displayed last term has degree less than $k(q-1)d$, hence is the new remainder. It has the old leading sign, and its degree drop is exactly $q\Delta-kd$. The finite list of divisors allows a single lower bound on $q$. Starting from 165 or 195 and iterating yields infinitely many squarefree exponents with negative remainders in every row. [The initial exact divisions](Signs.md)

There is a short test for the first digit at the top row of a proposed seed. Take $h=g>1$, $S=(X^g+1)/H$, and $d=\varphi(g)$. Then
$$
 [X^{d-1}](S\bmod H)=[X^{g-1}]S^2.
$$
Indeed $S/H'=-\zeta S^2/g$ at each primitive $2g$-th root, and $S$ vanishes at the other roots of $X^g+1$. The sum over all $g$ roots of the monomial $X^{j+1}$ vanishes unless $g\mid j+1$. In the degree range of $S^2$, the only possible contribution is $j=g-1$, with sum $-g$. This yields the identity. Reciprocity of $S$ also gives the coefficient of degree $g-2d+1$, with coefficients outside the degree range interpreted as zero.

## The symmetric pair

There are exponents for which the signs above cover both sides of a consecutive pair without requiring two disjoint sets of exponent primes. Take $g=165^t$ for any sufficiently large fixed $t$. For every $h\mid g,\ h>1$, both $X^g+1$ modulo $\Phi_{2h}^k$ and $X^g-1$ modulo $\Phi_h^k$ have a negative leading remainder at some common level $k$.

To prove this, write $s=\operatorname{rad}(h)$, $Y=X^{h/s}$, and $m=g/h$. The prime-power form of the cyclotomic identity gives $\Phi_{2h}(X)=\Phi_{2s}(Y)$ and $\Phi_h(X)=\Phi_s(Y)$. The top polynomials become $Y^{sm}\pm1$. If $1<s<165$, at least one prime of 165 is missing from $s$, so $m\ge3^t$. Apply the theorem with base $s$, for the finitely many possible $s$. If $s=165$, the actual level-two remainder for $Y^{165}+1$ has degree 159 and leading coefficient $-1$. Modulo $\Phi_{330}^2$ the remainder for $Y^{165m}+1$ is precisely $m$ times this polynomial, since $m$ is odd. Its odd degree gives the same sign on the minus side. Substitution of the odd power $X^{h/s}$ preserves degrees relative to the divisor and preserves parity.

Now take $z=1+2^n$. The row $z-1$ on the minus side contains only the prime 2. The row $z+1$ on the plus side has the explicit cubic-level negative remainder. Thus every moving odd prime divisor of either $(z^g-1)/2$ or $(z^g+1)/2$ lies on a row admitting a negative remainder. To turn a sign into a carry at the divided sites one needs the quotient term modulo 2 as well. Write $z^g\pm1=QH^k+R$, $p\mid H(z)$, $H(z)=bp$. At any bounded shift $j$, the fraction of the divided site over $p^k$ is
$$
 \tfrac12 Q(z)b^k + \frac{R(z)+2j}{2p^k}.
$$
When $Q(z)b^k$ is even, a short negative error lies in the upper half modulo one. When it is odd, a short negative error lies just below one half. For this second parity a negative remainder alone gives no carry. If $h>1$, $z$ is odd and both row values $\Phi_{2h}(z)$, $\Phi_h(z)$ are odd. The extra parity check therefore reduces to $Q(1)\bmod2$. The undivided sites $z^g-1,z^g+1$, at distance two, have integral quotient terms and need only the size and sign of the shifted remainder. All of these constructions still leave primes whose cofactors are too large for the short-error estimate. [Actual-prime bounds and carry criterion](README.md)
