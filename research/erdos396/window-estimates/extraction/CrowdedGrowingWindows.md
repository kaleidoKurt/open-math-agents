# How many long descending endpoints can miss a fixed run?

Write $C_n=\binom{2n}{n}$, $D_K(n)=n(n-1)\cdots(n-K+1)$, and $G=\{x\ge1:x\mid C_x\}$. Fix $L\ge1$. For an interval $I$ of $H\ge1$ integers, let $B_{K,L}(I)$ count endpoints $n\in I,\ n\ge K$, for which $D_K(n)\mid C_n$ but the sites $n-K+1,\ldots,n$ contain no $L$ consecutive elements of $G$.

There exist $M_0(L),c_L,C_L>0$ and $0<\beta_L<1$ such that **for every** $M_0(L)\le M\le K$ and every such $I$,
$$
B_{K,L}(I)
\le \exp(C_LM^{\beta_L})\bigl(1+H\exp(-c_LK\log M)\bigr).
\tag{1}
$$
The constants depend on $L$ alone and the height of $I$ is arbitrary. In fact (1) still holds if only the $M$ sites ending at $n$ must lack an $L$-run. The auxiliary width $M$ controls how many prime and residue choices must be counted. The original width $K$ controls their simultaneous modulus.

## Finding enough primes in the last $M$ sites

At a failed site, choose a deficient prime $p$, meaning $\kappa_p(x)=v_p(C_x)<v_p(x)$. The disjoint $L$-blocks in the last $M$ sites give at least $\lfloor M/L\rfloor$ distinct failures. All their deficient primes obey $p\le2M$. Indeed $D_M(n)\mid C_n$. If $p>2M$ divides $x=n-i,\ 0\le i<M$, the quotient $C_n/C_x$ has valuation zero: its $i$ successive ratios have denominators $x+h$ and numerators $2(2x+2h-1)$, all $p$-units for $1\le h\le i$. Thus $\kappa_p(x)=\kappa_p(n)\ge v_p(x)$.

Take, for example, $\beta=\beta_L=\exp(-1/(16L))$. A sufficiently small $\alpha=\alpha_L>0$ and sufficiently large fixed prime cutoff $P=P_L$ give the following four uniform bounds in an arbitrary interval of $M$ positive sites.

1. For any fixed $p\le P$, deficient sites have proportion $o(1)$ uniformly over translations. For completeness, valuations above a fixed $T$ cost at most $p^{-T}+M^{-1}$. A remaining deficient site has fewer than $T$ carries. In its first $d=\lfloor\frac12\log_p M\rfloor$ base-$p$ digits, each digit at least $\lceil p/2\rceil$ forces a carry. These digits have binomial frequency under the uniform residue measure; the interval differs from that measure by at most $p^d/M$ in total variation. Let $M$ tend to infinity and then $T$ tend to infinity. The finite union over $p\le P$ costs $o(M)$ sites.
2. For $P<p\le2M$, sites having $p^2\mid x$ cost at most $M\sum_{p>P}p^{-2}+\pi(2M)$. This is $<M/(8L)$ for $P$ fixed sufficiently large and then $M$ sufficiently large.
3. At a simple failure $x=pu,\ p\nmid u,\ \kappa_p(x)=0$. The positive integer $u$ has no carry and all its digits are below $p/2$. For odd $p\le M^\alpha$ let $h=\lfloor\log_p M\rfloor$. The admissible quotients form a subinterval of at most $M/p+1$ integers. Count the allowed low $h-1$ digits: any interval of $m$ integers hits a given residue class modulo $p^{h-1}$ at most $1+m/p^{h-1}$ times. As $p^{h-1}\le M/p$, the count is at most $3(M/p)(2/3)^{h-1}$. The reciprocal prime mass in each band $M^{1/(h+1)}<p\le M^{1/h}$ is uniformly bounded. For a lower endpoint $y\ge2$, the band is inside $(y,y^2]$, and Mertens' estimate gives the bound. For $y<2$ it contains at most the primes below 4. The total incidence is at most an absolute constant times $M\sum_{h\ge\lfloor1/\alpha\rfloor}(2/3)^{h-1}$, which is $<M/(8L)$ for $\alpha$ sufficiently small. There is no simple failure at 2.
4. For $M^\beta<p\le2M$, counting all multiples costs at most $M(\log(1/\beta)+o(1))+\pi(2M)<M/(8L)$ for $M$ sufficiently large, by Mertens.

Thus at least $M/(4L)$ distinct sites are simple failures at primes in $(M^\alpha,M^\beta]$, once all thresholds have been fixed and $M$ is large. Let $S$ be the set of those primes. Counting their multiples with the endpoint error included gives
$$
M\sum_{p\in S}1/p+\pi(M^\beta)\ge M/(4L),
\qquad
\sum_{p\in S}1/p\ge1/(8L).
\tag{2}
$$
This argument counts actual failures in the window. It does not assume independence of the sites or primes.

## The full descending demand fixes the large modulus

For $p\in S$ choose a simple failed $x=n-i$ with $i<M$. Here $i\ge1$, since $n\mid D_K(n)\mid C_n$. The ratio identity is
$$
\kappa_p(n)-\kappa_p(x)
=v_p\!\left(\prod_{j=0}^{i-1}(2(n-j)-1)\right)-v_p(D_i(n)).
$$
For any power $p^h$, the number of its multiples in either product is one of $\lfloor i/p^h\rfloor,\lceil i/p^h\rceil$, since both steps 1 and 2 are units at the odd prime $p$. The difference of these counts is at most one, and is nonpositive above the highest valuation in the odd product. Since $\kappa_p(x)=0$, some $j_p<i<M$ consequently satisfies
$$
v_p(2(n-j_p)-1)\ge\kappa_p(n)\ge v_p(D_K(n))\ge v_p(K!)\ge\lfloor K/p\rfloor .
\tag{3}
$$
The $K!$ term follows from $D_K(n)=K!\binom nK$. Applying (3) at full width, even though (2) was located in a shorter prefix, is the essential gain.

For fixed $S$ and choices of $j_p$, the endpoint $n$ belongs to one residue class modulo $Q=\prod_{p\in S}p^{\lfloor K/p\rfloor}$ by CRT. From $\lfloor K/p\rfloor\ge K/(2p)$ and (2),
$$
\log Q\ge \frac{\alpha}{16L}K\log M.
$$
There are at most $(M+1)^{\pi(M^\beta)}\le\exp(C_LM^\beta)$ choices of $S,j_p$, using the elementary Chebyshev bound for $\pi$. Each class contributes at most $1+H/Q$ endpoints of $I$. This proves (1), for example with $c_L=\alpha/(16L)$.

As an independent finite check on the potentially costly step (3), for $p=3,5,7,11,17,23,31$, $n\le24000$, and $(K,M)=(8,5),(15,8),(24,10),(36,12),(48,16),(64,24)$, a direct floor-sum computation found 3,765 simple-failure incidences under the single-prime descending test. All satisfied (3), including 29 with $v_p(K!)>\lfloor K/p\rfloor$. At $p=3,K=15,M=8,n=368,i=5$, the maximum on the left, $\kappa_p(n)$, and $v_p(15!)$ are all 6.

## When the count forces Erdős #727

Suppose $K_s\to\infty$ and $I_s$ contains $N_s\to\infty$ distinct width-$K_s$ descending endpoints. Let $H_s$ be its length. A sufficient hypothesis, independent of $L$, is
$$
\log(H_s/N_s)=o\!\left(K_s\min\{\log K_s,\log\log N_s\}\right).
\tag{4}
$$
Indeed take $M_s=\min(K_s,\lfloor\log N_s\rfloor)$. It tends to infinity and $\log M_s\sim\min(\log K_s,\log\log N_s)$. For each fixed $L$, $M_s^{\beta_L}=o(\log N_s)$ and $M_s^{\beta_L}=o(K_s\log M_s)$. Divide (1) by $N_s$. The isolated CRT term tends to zero by the first comparison, and the $H_s/Q$ term tends to zero by the second comparison and (4). **For each fixed $L$, a proportion $1-o(1)$ of the specified descending endpoints therefore contains an $L$-run in its last $M_s$ sites.** The threshold in $s$ may depend on $L$. The established equivalence between arbitrarily long runs in $G$ and #727 gives infinitely many squared windows at every fixed length. [Equivalence and checked proof](https://github.com/kaleidoKurt/open-math-agents/blob/fcf33a369d6750e3c4af8606d5b7ec858cbbd55f/research/erdos396/aligned-runs/Equivalence.md)

For example, $\log H_s=o(K_s\log K_s)$ and $N_s\ge\exp(cK_s^\eta)$ for any fixed $c,\eta>0$ suffice. The same conclusion follows for $N_s\ge K_s^\eta$ and $\log(H_s/N_s)=o(K_s\log\log K_s)$. At the sparsest end, $N_s\to\infty$ with $\log(H_s/N_s)=O(K_s)$ suffices. The $1$ in the individual CRT class bound remains essential for a bounded population in an arbitrarily translated interval.

Conversely, if #727 fails, some fixed $L$ has no run anywhere in $G$. For every $B\ge0$, choose $M=\max(M_0(L),\lceil\exp((B+1)/c_L)\rceil)$, rounded up to an integer. When $K\ge M$ and $H\le\exp(BK)$, (1) bounds the **entire** descending population in any translated length-$H$ interval by
$$
2\exp(C_L M^{\beta_L})\le \exp(A_L\exp(A'_L B))
$$
for constants $A_L,A'_L$ independent of $B,K,H$ and the interval's location. This conclusion supplies a uniform upper bound conditional on failure of #727. The argument supplies no population of descending endpoints by itself.
