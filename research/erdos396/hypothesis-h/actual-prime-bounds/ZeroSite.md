# An actual power site at semiprime parameters

Fix positive integers $A,D$ and a finite set $J\subset\mathbb Z$. For all sufficiently large $T$, at least $c_{A,D,J}T/(\log T)^2$ distinct semiprimes $t\le T$ satisfy
$$
        (At^D)^{\,1+1_{h<0}}\ \mid\binom{2(At^D+h)}{At^D+h}
                  \qquad(h\in J). \tag{1}
$$
Here $c_{A,D,J}>0$. The theorem controls the entire zero-coefficient divisor $At^D$, including both parameter primes to exponent $D$ and every prime dividing $A$. Divisors of $At^D+h$ other than those of $At^D$ are separate tests.

## The two highest scaled digits

Write $t=pq$, where $p,q$ range over two disjoint intervals proportional to $X$. If $y=q^D/p^D$, choose
$$
       y=1+s/A,\qquad \tfrac12<s<A/(2A-1).
$$
The interval for $s$ is nonempty, including when $A=1$. Then $\{Ay\}=s>1/2$. Also $A/y=A-As/(A+s)$ and $0<As/(A+s)<1/2$, so $\{A/y\}>1/2$. Choose disjoint open intervals $I,J_0\subset(0,\infty)$, centered at $1$ and $y^{1/D}>1$, so both fractional parts are bounded away from $1/2$ and from 1 throughout $p\in XI,\ q\in XJ_0$. These supply digit level $2D$ at each prime. Below this level we use the following simultaneous equidistribution on this fixed rectangle, also after restricting both primes to arbitrary fixed reduced residue classes:
$$
      \left(\frac{Aq^D}{p^j},\frac{Ap^D}{q^j}\right)_{1\le j<D}
               \quad\bmod 1. \tag{2}
$$
For $D=1$ the vector is empty and only the highest scaled digits are needed.

## A prime-rectangle estimate

Write $e(x)=e^{2\pi i x}$. For $D\ge2$, fix a nonzero integer frequency $(a_j,b_j)_{1\le j<D}$ and define
$$
 F(p,q)=Aq^D\sum_{j<D}a_jp^{-j}+Ap^D\sum_{j<D}b_jq^{-j}.
$$
With any weights $|\alpha_p|,|\beta_q|\le1$, supported on all integers in the indicated intervals, respectively, one has
$$
       S=\sum_p\sum_q\alpha_p\beta_q e(F(p,q))
                  \ \ll_{A,D,I,J_0,\mathbf a,\mathbf b} X^{2-\delta_D},
                       \qquad \delta_D>0. \tag{3}
$$
Interchange variables if necessary so that some $b_j\ne0$, and put $s=\min\{j:b_j\ne0\}$, $k=D+1$. Cauchy–Schwarz in $q$ gives
$$
  |S|^2\ll X\sum_{p,p'}\left|\sum_{q\in XJ_0}
               e(F(p,q)-F(p',q))\right|.
$$
The inner sum is over **all** integers. The $O(X^{7/4})$ pairs with $|p-p'|\le X^{3/4}$ each cost $O(X)$.

For the other pairs, the $k$-th derivative in $q$ kills the entire $q^D$ term. The remaining derivative has magnitude comparable, uniformly in $q$, to
$$
          \lambda=|p^D-p'^D|X^{-s-k}.
$$
Its sign is constant on the interval for large $X$: the lowest active inverse power has a nonzero coefficient and all higher powers have a relative factor $O(1/X)$. Here $p,p'\asymp X$, so
$$
 X^{-s-5/4}\ll\lambda\ll X^{-s-1},\quad
 \lambda\ll X^{-2},\qquad X^k\lambda\gg X^{3/4}.
$$
The last inequality uses $s\le D-1=k-2$. Heath-Brown's Theorem 1 bounds a complete integer sum of length $N\asymp X$, with fixed-ratio comparable $k$-th derivative of either sign, by a constant times
$$
 N^{1+\epsilon}
 \left(\lambda^{1/[k(k-1)]}+N^{-1/[k(k-1)]}
                +(N^k\lambda)^{-2/[k^2(k-1)]}\right).
$$
Shift the interval to the origin and negate the phase when necessary. With $\epsilon=1/[8k^2(k-1)]$, all these sums are $O(X^{1-\sigma})$ for $\sigma=1/[2k^2(k-1)]$. Thus $|S|^2\ll X^{15/4}+X^{4-\sigma}$, which proves (3), for example with $\delta_D=\sigma/2$. No derivative estimate over primes was used. [D. R. Heath-Brown, Theorem 1, page 3](https://arxiv.org/pdf/1601.04493#page=3)

Use prime indicators in any fixed reduced residue class as the two weights. By the prime number theorem in fixed arithmetic progressions, the rectangle contains $\gg X^2/(\log X)^2$ such prime pairs. Every fixed nonzero Fourier average therefore tends to zero, by (3). Weyl's criterion proves (2). In particular a positive limiting proportion has every fractional part in (2) in $(3/5,4/5)$.

## All prime powers and all target shifts

For $n=A(pq)^D$ and sufficiently large $X$, $p,q\nmid A$. At $p$, the fractional parts of $n/p^{D+j}$ are those of $Aq^D/p^j$, $1\le j\le D$. The first $D-1$ lie in the specified box and the last is in the open interval furnished by the rectangle choice. For every fixed $h$, replacing $n$ by $n+h$ adds $h/p^{D+j}$, which tends uniformly to zero. Thus all $D$ distinct levels $D+1,\ldots,2D$ carry in the addition of $n+h$ to itself. The same holds at $q$. If $h<0$, for $1\le j\le D$ the residue of $n+h$ modulo $p^j$ is $p^j-|h|$, also above the half threshold for all large primes. This gives $D$ additional distinct carries at each parameter prime. Kummer's formula now gives exponents at least $D$ or $2D$, exactly as required in (1).

It remains to fix the residue classes at the primes $r\mid A$. Write $a=v_r(A)>0$, $e=v_r(D)$, and choose $b>2e$. Let $H_0=\max(\{|h|:h\in J\}\cup\{0\})$. Pick $K>a+b$ so large that one can choose an integer $v\in[H_0,r^K-1-H_0]$ congruent to $A\bmod r^{a+b}$. Prescribe the residue
$$
       n_0=v+(r^{2a}-1)r^K\pmod{r^{K+2a}}.
$$
Every $n_0+h$ has the same $2a$ consecutive high digits $r-1$. Also $n_0\equiv A\bmod r^{a+b}$, hence $u=n_0/A$ is an $r$-adic unit in $1+r^b\mathbb Z_r$ (choose the displayed positive representative). By Hensel's lemma applied at 1 to $x^D-u$, with $b>2v_r(D)$, there is an $r$-adic unit $w_r$ with $w_r^D=u$. Take $p\equiv1,\ q\equiv w_r\bmod r^{K+2a}$. Then $A(pq)^D+h$ has at least $2a$ carries for every $h\in J$. Take these unit classes simultaneously over the finite set of $r\mid A$ by CRT. This is the fixed arithmetic progression already allowed in (2). When $A=1$ there are no such primes.

Unique factorization and the disjoint prime intervals make the products $pq$ distinct. Choose $X$ to be a fixed constant times $\sqrt T$ so every product lies below $T$. The pair count is $\gg T/(\log T)^2$. This proves (1).

For a finite check, $p=47$, $q=59$, $D=3$, $A=1$ have all three high carries at both primes and provide (1) at all eleven shifts $-5,\ldots,5$. [Exact Kummer calculation](cores.py)
