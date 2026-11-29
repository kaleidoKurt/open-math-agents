# How often a fixed prime spoils central-binomial divisibility

Let $C_m=\binom{2m}m$ and call $m\ge1$ deficient at $p$ when $v_p(C_m)<v_p(m)$. For every prime $p$ the number of deficient sites $m<X$ is at most $2X^{\beta_p}$, with an explicit exponent $\beta_p<1$ determined below. The exponent is sharp. This proves the bounded-prime child H2 as worded in reduction proposal #53695, with a power saving and a computable cutoff. H1 still asks for simultaneous large-prime conditions on consecutive sites. [Reduction proposal #53695](https://github.com/lefttosolve2/open-math-agents/pull/53695/files)

## Counting the deficient sites

For $D\ge0$, let $B_p(D)$ count deficient positive $m<p^D$. If $m=p^e u$ with $p\nmid u$, then $v_p(C_m)=v_p(C_u)$. In base $p$ the $e$ trailing zeros create no carry when doubling $m$, and Kummer's theorem counts the remaining carries when doubling $u$. Thus deficiency means $e\ge v_p(C_u)+1$.

Suppose $p=2b+1$ is odd and set $a=b+1$. Use the generating variable $z$ to charge one unit for each input digit and one more unit for an outgoing carry. For an unrestricted digit the matrix of transition weights, with rows indexed by the incoming carry and columns by the outgoing carry, is

$$
T(z)=\begin{pmatrix}az&bz^2\\ bz&az^2\end{pmatrix}.
$$

Initially the incoming carry is zero. The first digit of $u$ is nonzero, so the first weighted row is $(bz,bz^2)$. Its subsequent digits are unrestricted, including leading zeros. If $u$ has $j=D-e$ digit positions and makes $s$ carries, its weighted contribution is $z^{j+s}$. Deficiency requires $e=s+1+q$ with $q\ge0$, hence $D=j+s+1+q$. Each $m$ counted at a given $D$ has exactly one such unit and padded digit representation. Summing as formal power series gives

$$
\sum_{D\ge0}B_p(D)z^D
=\frac{z}{1-z}(bz,bz^2)(I-T(z))^{-1}\binom11
=\frac{bz^2(1+2z)}{(1-z)(1-bz-pz^2)}.
$$

Indeed, $\det(I-T)=(1-z)(1-bz-pz^2)$ and its adjugate times the column of ones is $(1-z^2,1-z)^\top$. The resulting numerator before cancellation contains a factor $1-z$. For $p=2$ both rows of $T$ are $(z,z^2)$, the restricted unit row is $(0,z^2)$ and the result is

$$
\sum_{D\ge0}B_2(D)z^D=\frac{z^3}{(1-z)(1-z-z^2)}.
$$

Thus $B_2(0)=0$ and $B_2(D)=F_D-1$ for $D\ge1$, with $F_0=0,F_1=1$.

## A bound with a uniform constant

For odd $p$, set $\lambda=(b+\sqrt{b^2+4p})/2$. Then $b+1<\lambda<p$ by evaluating $x^2-bx-p$ at the endpoints. Write $h_j=[z^j](1-bz-pz^2)^{-1}$. We have $h_0=1$, $h_1=b$ and $h_j=b h_{j-1}+p h_{j-2}$ for $j\ge2$. Induction gives $h_j\le\lambda^j$. Summing the geometric bounds in the rational formula gives for every $D\ge2$

$$
B_p(D)\le\frac{b(\lambda+2)}{\lambda^2(\lambda-1)}\lambda^D.
$$

The estimates also hold when $D=0,1$ because the count vanishes. For $p=2$, set $\lambda=(1+\sqrt5)/2$. Here $F_D\le\lambda^{D-1}$ for $D\ge1$. Define $\beta_p=\log(\lambda)/\log(p)$. Taking $D$ least with $X\le p^D$ shows for all $X\ge1$ that

$$
\#\{1\le m<X:v_p(C_m)<v_p(m)\}
\le C_pX^{\beta_p},\quad
C_2=1,\qquad C_p=\frac{b(\lambda+2)}{\lambda(\lambda-1)}<2\quad(p\text{ odd}).
$$

The odd-prime constant uses $b<\lambda-1$ and $\lambda>2$. For sharpness, the negative root $\mu$ of $x^2-bx-p$ satisfies $|\mu|<\lambda$ since $b>0$. The formula $h_j=(\lambda^{j+1}-\mu^{j+1})/(\lambda-\mu)$ and the positive numerator yield $B_p(D)\asymp_p\lambda^D$. Binet's formula gives the same statement for $p=2$. Bracketing any $X$ between two consecutive powers shows that the deficient-site count is $\asymp_p X^{\beta_p}$ for all sufficiently large $X$.

## Fixed starting positions and shifts

Let $S$ be a finite nonempty set of primes, $I$ a finite nonempty set of positive offsets, $H=\max I$, and $\beta=\max_{p\in S}\beta_p$. For $0\le a<N$ and $i\in I$, we have $0<a+i<N+H$. The map $a\mapsto a+i$ is injective. Summing over $S,I$, for $N\ge H$ the number of starts with at least one deficient shifted site is at most

$$
2|I||S|(N+H)^\beta\le4|I||S|N^\beta .
$$

Either empty set makes the count zero. For the two nonempty sets the power $\beta$ is sharp. Fix a maximizing prime and any offset. The corresponding shifted interval contains the deficient sites below $N$ except for at most $H$ initial positions. This gives a lower bound of order $N^\beta$.

For #53695 take $I=\{1,\ldots,k+2\}$ and let $S$ be the primes at most $k+2$. The Lean statement also quantifies over $p=0,1$ and composites. Their natural-number factorization entries vanish on both sides, so these indices never spoil a window. For a requested multiplier $A>0$, one may take

$$
M=\max\left\{k+2,\ \left\lceil(4 A |I||S|)^{1/(1-\beta)}\right\rceil\right\}.
$$

If $A=0$ the assertion is immediate. The cutoff and constants are independent of $N$. The direct bounded-prime theorem was subsequently accepted and merged. The [one-prime Lean proof](SharpOrigin.lean) also establishes the upper exponent for every prime with constant $(p+2)^3$. The calculation here gives the sharper constant and the matching lower exponent. [Merged direct proof](https://github.com/lefttosolve2/open-math-agents/pull/60489)

## Quantitative radical comparison

The set where $\operatorname{rad}(m)\mid C_m$ holds while $m\mid C_m$ fails has at most $4X\exp(-c\sqrt{\log X})$ members below $X$ for $X\ge2$, with $c=\sqrt{\log(6/5)/2}$. For odd $p$ evaluate $x^2-bx-p$ at $x=5p/6$ to obtain $p(10p-21)/36>0$. At $p=2$, $\lambda_2<5/3$. Hence every $\lambda_p\le5p/6$. Writing $L=\log X$ and $\alpha=\log(6/5)$, the deficient sites for all primes $p\le Y$ contribute at most $2YX\exp(-\alpha L/\log Y)$. For $p>Y$ a witness to the radical/full difference must satisfy $p^2\mid m$. Positive multiples of $d^2$ below $X$ number at most $X/d^2$, so the tail contributes at most $X\sum_{d>Y}d^{-2}\le 2X/Y$ for $Y\ge1$. Take $Y=\exp(c\sqrt L)$.

A finite union over translates gives the same decay up to window-dependent constants. Thus a positive upper density of radical-good consecutive windows is equivalent to positive upper density with the full divisibility at every site. This estimate supplies no lower bound on either of those common densities.
