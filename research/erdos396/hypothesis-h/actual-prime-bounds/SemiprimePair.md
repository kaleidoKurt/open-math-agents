# Paying the two prime factors of the linear term

Fix $g=165^t$ with $t\ge2$, write $C(n)=\binom{2n}{n}$, and define the consecutive sites
$$
 z=1+2pq,\qquad s=\frac{z^g-1}{2},\qquad s+1=\frac{z^g+1}{2},
 \qquad W=s(s+1).
$$
There are constants $\eta_g,c_g>0$ such that, for every sufficiently large $T$, at least $c_gT^2/(\log T)^2$ distinct such $z\asymp_g T^2$ have the following property. Every prime in the list below pays its full part of both $W\mid C(s+1)$ and $W^2\mid C(s-1)$.

* Every prime at most $T^{\eta_g}$.
* Both $p$ and $q$, which have size comparable to $T$ and divide $s$ exactly once.
* For any fixed $\epsilon>0$, every prime $\ell$ exceeding $H(z)^{239/240+\epsilon}$ in any of the cyclotomic factors $H(z)$ of $z^g-1$ and $z^g+1$, once $T$ is sufficiently large in terms of $g,\epsilon$.

Here $p,q$ are distinct primes in two disjoint proportional intervals. In particular the entire linear factor $z-1$ is paid. The other linear factor $z+1$ is included in the last cutoff. The middle interval of primes on the other factors remains open. A separate theorem gives positive lower natural density for complete adjacent successes among all integers. This result locates which actual prime factors can fail on this particular family. [Ambient adjacent-density theorem](https://github.com/kaleidoKurt/open-math-agents/blob/d8ff82f394bac76c8a2b854f050fabbf3fee67f4/research/erdos396/consecutive-divisibility/Consecutive.md)

## The two prescribed primes

Put $A=2^{g-1}$. Choose $1/2<e<A/(2A-1)$, and choose a ratio $r>1$ with $r^g=1+e/A$. Then the two numbers $A r^g=A+e$ and $A/r^g=A-Ae/(A+e)$ both have fractional part strictly in $(1/2,1)$. Pick two fixed disjoint closed intervals $I,J\subset(0,\infty)$ of positive length about 1 and $r$, narrow enough that these strict inequalities hold with a uniform margin whenever $p/T\in I,\ q/T\in J$.

At either of the two binomial inputs $n=s+1,s-1$ we have the uniform estimates
$$
  n/p^{2g}=A(q/p)^g+O_g(T^{-2}),\qquad
  n/q^{2g}=A(p/q)^g+O_g(T^{-2}).
$$
The level $2g$ therefore supplies a carry at both parameter primes. For large $T$, expansion of $(1+2pq)^g$ gives $v_p(s)=v_q(s)=1$, since $p,q$ exceed $2g$. At the earlier input $s-1$ both primes also give the level-one carry. This proves both tests at $p,q$. This calculation uses only continuity of two top-level ratios. A related theorem supplies arbitrarily many high levels at the entire divisor $At^D$. [Power-site theorem](ZeroSite.md)

## The other large factors

For $h\mid g,\ h>1$, let $a=\operatorname{rad}(h)$, $Y=z^{h/a}$, and $m=g/h$. The two rows $H=\Phi_h(z),\Phi_{2h}(z)$ are evaluations of $\Phi_a(Y),\Phi_{2a}(Y)$. Both have odd values at odd $z$. On dividing $Y^{am}\pm1=QH^k+R$, the divided-site residue at a prime $\ell\mid H$ has main term $Q(Y)(H/\ell)^k/2$ and signed error $R(Y)/(2\ell^k)$. The numerator of the main term has parity $Q(1)$. The finite certificates give a level with negative leading error if $Q(1)$ is even, and positive leading error if it is odd. In both cases a sufficiently short nonzero error gives a carry. The choices satisfy $k\varphi(a)\le240$ and $\deg_Y R\le k\varphi(a)-1$. Therefore $\ell>H^{239/240+\epsilon}$ makes the error tend to zero, for fixed $g$, uniformly over all such primes. The same sign holds for the bounded shifts to the two binomial inputs, since all the certified remainders have positive degree. [Signs, parities and exact binomial-coefficient certificates](HalfPair.md)

For $h=1$, the minus row is $2pq$. For the plus row $H=z+1$, the level-three remainder is $gH-\binom g2H^2$. The quotient has even main numerator at an odd tested prime because $H/\ell$ is even. The negative quadratic remainder yields the claimed cutoff here as well. In any row a prime exceeding this threshold occurs just once for large $T$. Away from the fixed primes dividing $2g$, different factors of a given site have disjoint roots modulo $\ell$, by separability of $X^g\pm1$. Consecutive sites have no common prime. At $s-1$, the residue modulo a large prime at the two sites is $-1$ or $-2$, supplying the second carry.

## The lower cutoff on the same set of pairs

First prescribe all the tests for any fixed finite set of primes, including every prime up to a constant $B>2g$ to be chosen. Choose a negative integer $u$ with $u\equiv1$ at every prime in the set, and with $z_*=1+2u<-1$. At this negative integer both binomial inputs in the displayed formulas for $s\pm1$ are also negative. Their $p$-adic digits are eventually constantly $p-1$, for each fixed prime. Fix enough digits to pay twice the valuation of $W$, as well as enough to fix that valuation. The sites and inputs here are integer polynomials in $u$, since the numerator of $s$ is $(1+2u)^g-1$. Thus there is a single positive modulus $V$ supported on this finite set such that these conditions hold whenever $pq\equiv u\bmod V$. Restrict to $p\equiv1,\ q\equiv u\bmod V$. Both classes are units. The prime number theorem in fixed arithmetic progressions gives $\asymp_{g,V} T^2/(\log T)^2$ pairs in the chosen intervals.

Fix any of these $p$, and write $y$ for the variable $q$. At each prime $B<\ell\le T^{1/(3H_0)}$, $\ell\ne p$, the two site polynomials in $y$ have at most $2g$ roots altogether. The roots are simple and disjoint. In a root class modulo $\ell$, the site value divided by $\ell$ permutes residue classes modulo $\ell^j$, by the unit derivative and successive lifting. Set $U=T^{1/3}$ and $k=\lfloor\log U/\log\ell\rfloor$. Count as exceptions every second power dividing either site. At a simple occurrence, also count the parameters where all of the first $k-1$ higher digits of the site are below $(\ell+1)/2$. Every other parameter has a higher carry at both endpoints and a separate level-one carry at the earlier endpoint. Indeed the marked residue of the site is a multiple of $\ell$, at least $\ell/2$ above the midpoint and at least $\ell$ below the next period. Bounded endpoint shifts preserve it.

In the interval $TJ$, Brun–Titchmarsh bounds the relative frequency of any unit class of $y\bmod\ell^k$, conditional on $y\equiv u\bmod V$ and on $y$ being prime, by $5/\varphi(\ell^k)$ for all sufficiently large $T$. To see this, the combined modulus is at most $VU=O_V(T^{1/3})$, the interval length is $|J|T$, and the denominator is the prime number theorem count for the one fixed class modulo $V$. Nonunit classes contribute nothing in these ranges. The same bound holds for modulus $\ell^2$ when $H_0\ge2$. Consequently the relative loss, uniformly in $p$, is
$$
 \ll g\sum_{\ell>B}\ell^{-2}
  +g\sum_{\ell\le U^{1/H_0}}
       \frac{(2/3)^{\lfloor\log_\ell U\rfloor-1}}{\ell}.
$$
The sums here run over primes. In a band $K\le\lfloor\log_\ell U\rfloor<2K$, the prime reciprocal sum is bounded by an absolute constant, by Mertens' estimate on $(y,y^2]$, including $y<2$ by direct inspection. Summing over $K=2^jH_0$ shows that the second contribution tends uniformly to zero as $H_0$ increases. Choose integers $B,H_0$ so that the total loss is less than one half. Taking $\eta_g=1/(3H_0)$ proves the result after summing over $p$. Unique factorization and the disjoint prime intervals make all the resulting $z$ distinct. The higher-digit count adapts the polynomial local estimate credited to @pmaster and the aligned-window work of @Thunfischpirat, @sobrien032 and collaborators. [Montgomery and Vaughan, *The large sieve*](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf) · [Original aligned-window argument](https://lefttosolve.com/api/desk/board?problem=Erdos396.erdos_396&since=383566)
