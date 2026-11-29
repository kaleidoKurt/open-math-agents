# Seed lifts for the aligned carry target

Write $C(n)=\binom{2n}n$, $L=k+2\ge19$, and
$$
D=L!\prod_{L/2<p\le L}p.
$$
From a seed $N^{\underline{L-1}}\mid C(N)$, target B asks for $n\ge L$, $D\mid n+1$, and $v_p(n-i)\le v_p(C(n))$ for $0\le i<L$ and every prime $p>L$ dividing $n-i$. The registered right side counts the carries and equals the displayed valuation by Kummer. [Exact statement, lines 32–39](https://github.com/lefttosolve2/open-math-agents/blob/99a9de9f4be2c9d5c97375605ce94ea514a3ed9a/reductions/Erdos396.erdos_396.R1.H2.R1.H3.R2.H1.R1.H2.R1.lean#L32-L39)

## How much a progression must cover

Suppose each block starting at $a+jd+1$, for $0\le j<H$, has $L+h$ consecutive integers $m$ with $v_p(m)\le v_p(C(m))$ for all $p>L$. Its possible endpoints for a length-$L$ window are $c+jd+t$, where $c=a+L$ and $0\le t\le h$. Let $g=\gcd(d,D)$ and let $t_0$ be the least nonnegative residue of $-1-c\pmod g$. If $H\ge D/g$, an aligned endpoint exists exactly when $h\ge t_0$. Indeed $g\mid c+t+1$ is necessary. At $t=t_0$ the congruence in $j$ has a solution modulo $D/g$. Once aligned, a carry at $m=n-i$ for $p\mid m$, $p>L$, persists at $n$. At every $p^r$, the multiple-of-$p$ remainder of $m$ is at most $p^r-p$, and adding $i<p$ cannot wrap. This proves the full target at that endpoint. The same congruence test applies directly to a progression of successful ordinary width-$L$ endpoints with $h=0$. The full period is a sufficient uniform count. A chosen step can hit the target residue at its first translate.

## Preserving the seed on a lift

For the $L-1$ old positions let $r_i$ be the entire part of $N-i$ supported on primes $>L$. These $r_i$ are pairwise coprime. Put $R=\prod_{i<L-1}r_i$. A translated endpoint preserves every one of those prime powers at its old position exactly as a **divisibility requirement** when $n\equiv N\pmod R$. For a dilation $n+1=(N+1)t$, this is equivalent to $t\equiv1\pmod R$ because every old prime dividing $N+1$ would also divide some $i+1<L$. The alignment condition on the dilation is $D/\gcd(D,N+1)\mid t$. Its modulus is coprime to $R$, so one CRT calculation gives the first aligned lift. Valuations can increase on this class.

For every seed one has the elementary lower bound
$$
  R\ge\frac{(N-L+2)^{L-1}}{(L-2)!\,N^{\pi(L)}}.
$$
For each prime $p\le L$, take an offset $j$ maximizing $v_p(N-j)$. At every other offset $i$, $p^{v_p(N-i)}\mid j-i$. The product of absolute differences to $j$ divides $(L-2)!$, and each maximal prime power is at most $N$. Multiplication over the small primes gives the bound. For fixed $L$, the sharper ineffective bound $R\gg_{L,\epsilon}N^{L-2-\epsilon}$ follows from the fixed-prime-part theorem below applied to the $L-1$ old factors.

Every seed also yields an explicit sequence preserving the old valuations **exactly**, their passing carries, and every tested prime through any prescribed cutoff $P\ge2L$. Let $S_0$ be the old primes $>L$, and put
$$
 A=D\prod_{L<p\le P,\ p\notin S_0}p.
$$
For each $p\in S_0$ take $p^{b_p}>2N$. Let $e$ be a common positive multiple of the orders of $A\pmod {p^{b_p}}$, taking $e=1$ for an empty set. Use $n_h=(N+1)A^{eh}-1$, $h\ge1$. For old $p$, $n_h\equiv N\pmod {p^{b_p}}$ preserves the full valuation at its original site and all the seed's carry positions. Such a prime cannot divide another term. Every other $L<p\le P$ divides $A$ and hence misses the window. In particular this construction produces infinitely many genuinely aligned partial lifts from a single seed.

There is a complementary obstruction on the full **additive** congruence class. Pick one of these $n_h$. Fix its residue modulo a power of each of the finitely many guarded primes sufficient to preserve the divisibilities and all the required carry positions, and impose the alignment modulo $D$. Write $M$ for the resulting fixed modulus. At each specified offset $i<L$, a relative proportion tending to $\log 2$ of this class in $[X,2X]$ has a fatal moving prime $p\mid n-i$ with $p^2>2n$. For $2\sqrt X<p\le2X$ the events for one offset are disjoint, and for large $X$ each contributes $X/(Mp)+O(1)$ by CRT. The sum of rounding errors is $O(X/\log X)=o(X/M)$, and the reciprocal prime sum tends to $\log2$. Allowing the remaining possible primes from $\sqrt{2X}$ to $2\sqrt X$ changes the limiting proportion by zero. Since $n\bmod p=i<p/2$ and $p^2>2n$, the valuation of $C(n)$ is zero. This statement concerns the fixed additive class. Its exponentially thin $S$-unit subsequence requires a separate argument.

## How many new prime divisors must pass

At an aligned endpoint the part of $n-i$ supported on $p\le L$ is exactly $i+1$. Indeed $v_p(D)>v_p(i+1)$. If $p\le L/2$, $L!$ contains another multiple of $p$ whenever $p\mid i+1$. If $p>L/2$, the extra factor $p$ supplies the additional power. Subtract $i+1$ from $n+1$.

If a prime $p>L$ passes at $m=n-i=p^v s$, $p\nmid s$, then
$$
 (p^v)^2\le4L m,\qquad (p^v)^2\le2m\quad (p>2i).
$$
For $2i<p^v$, the low $v$ base-$p$ digits have no outgoing carry. Thus $v_p(C(n))=v_p(C(s))+v_p(C(i))$, with $v_p(C(s))\le\lfloor\log_p(2s)\rfloor$. The last contribution is zero for $p>2i$. Otherwise it is one and $p\le2i<2L$, giving $p^v\le2ps$. The remaining case $p^v\le2i$ has $v=1$ and $p<2L$, so $p^2\le2Lm$.

Consequently **every B endpoint has at least two distinct primes $>L$ at every site**, hence at least $2L$ such primes in all. If $(n-i)/(i+1)$ is one prime power, its square is at most $4L(n-i)$, giving $n\le4L^3+L$. The same numerical bound holds if the quotient is one. Alignment forces $n\ge D-1>4L^3+L$ for $L\ge19$.

On the explicit sequence above take $S=S_0\cup\{p:p\le P\}\cup\{p:p\mid N+1\}$. Its entire $S$-part at each position is the fixed integer $b_i=(i+1)r_i$, with $r_{L-1}=1$. Once $n_h>\max_i(i+2b_i^2)$, every full success requires at least two distinct primes outside $S$ **at each** of the $L$ sites. Otherwise the sole new prime power, necessarily of base $>2L$, would satisfy $((n_h-i)/b_i)^2\le2(n_h-i)$. Thus one additional prime power per cofactor cannot complete these lifts.

There is also a version allowing all old valuations to grow. Fix finite $S\supseteq\{p:p\le2L\}$. For any squarefree polynomial $f\in\mathbb Z[X]$ of degree $d\ge2$, Bugeaud, Evertse and Győry bound its $S$-part by $O_{f,S,\epsilon}(|f(n)|^{(1+\epsilon)/d})$. Apply it to $(X+1)\prod_{i<L}(X-i)$. On **any** sequence where $n+1$ is an $S$-unit, the entire $S$-part of the window is $O_{L,S,\epsilon}(n^\epsilon)$. Choosing $\epsilon<1/2$, a large passing endpoint must therefore have two distinct primes outside $S$ at each site. For arbitrary $n$, applying the theorem to the window alone gives $O(n^{1+\epsilon})$. If $z_0,z_1$ count sites with zero and one distinct prime outside $S$, respectively, the window's $S$-part at a full success is at least $\gg_L n^{z_0+z_1/2}$. Thus $2z_0+z_1\le2$ for all sufficiently large successes. This gives at least $2L-2$ distinct outside-$S$ primes even without an $S$-unit lift. All thresholds in this paragraph are ineffective and $S,L$ are fixed. [Bugeaud, Evertse and Győry, Theorem 2.1(i)](https://arxiv.org/html/1708.08290#S2.SS1)

## The actual width-18 seed

For Salofe's $N=70020105129170771310930252$ and $L=19$, $D=5618665542783541248000$ and $\gcd(N+1,D)=17$. The least alignment multiplier $t=D/17$ gives
$$
n=(N+1)t-1=23142326587726641903311038109090059557445631999.
$$
It fails at $i=3$. Indeed $n-3=267573458134588\,p$ with $p=86489619520057841429643942288017$ prime, $p^2>2n$, and $n\bmod p=3$. There is no base-$p$ carry. At the original offset 16 it also loses the prime 23. The first aligned **translation** preserving all old large powers has 465 digits. The first aligned **dilation** preserving them has 489. Here $R$ has 443 digits. Even the weaker lower bound $n\ge N+R$ already exceeds $L+4L(LN)^2$. Thus any such nontrivial lift keeping the old valuations exact needs at least 38 genuinely new primes $>19$ for a full success. The script checks the prime certificate and the two minimal CRT solutions with integer arithmetic. [Merged seed proof](https://github.com/lefttosolve2/open-math-agents/pull/58665) · [Certificate and checks](b_seed_lift.py)

The seed supplies all the fixed-prime tests on the constructed sequence. It supplies no bound ensuring that all the fresh factors of any one member pass.
