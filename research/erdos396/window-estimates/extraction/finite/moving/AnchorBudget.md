# A descending witness in a periodic set of density tending to one

Let $C(x)=\binom{2x}{x}$, $\kappa_p(x)=v_p C(x)$, $D_H(n)=\prod_{0\le j<H}(n-j)$, and $G=\{x\ge1:x\mid C(x)\}$. The source hypothesis throughout is an **ordinary positive integer** $n\ge H$ such that $D_H(n)\mid C(n)$. Take $6\le M\le H$. The target sites are $n-j$, $0\le j<M$.

## A periodic sufficient condition

For odd primes $p\le2M-3$ and integers $u$ with $0\le u<M-(p+1)/2$, put

$$
 j_u=u+(p+1)/2,\qquad
 d_{p,u}=1+\lfloor j_u/p\rfloor+\lfloor(H-1-j_u)/p\rfloor .
$$

Forbid just the classes $p^{d_{p,u}}\mid2(n-u)-1$. Every endpoint outside their union has **all $M$ target sites in $G$**. In particular for $M\le(H+3)/3$, the allowed periodic set has density $1-O(1/\log H)$ as $H\to\infty$, uniformly in $M$. The proof counts residues, so the implication at an allowed endpoint is uniform in its absolute height.

Indeed, if $p$ fails at $x=n-j$, $j>0$, then

$$
 \Delta=\kappa_p(n)-\kappa_p(x)\ge 1+v_p(D_H(n)/x)
 \ge 1+\lfloor j/p\rfloor+\lfloor(H-1-j)/p\rfloor .
$$

For odd $p$ the exact central-binomial recurrence writes $\Delta$ as the difference between the valuations of $\prod_{u<j}(2(n-u)-1)$ and $D_j(n)$. At each prime-power level these counts differ by at most one, because both progressions of length $j$ cover residue classes modulo $p^k$ with unit step. Thus one of the numerator factors is divisible by $p^\Delta$; call its index $u<j$. Since $p\mid n-j$, $j-u\equiv(p+1)/2\bmod p$. Hence $j\ge j_u$ and the floor sum defining $d_{p,u}$ is the same at $j$ and $j_u$. Always $d_{p,u}\ge d_p=\max(\lfloor H/p\rfloor,1+\lfloor(H-M)/p\rfloor)$. If $p>2M-3$ there is no permitted $u$. At 2, binary digit-sum subadditivity bounds the carry decrease by $s_2(j)$, and the other descending factors provide at least $\lfloor H/2\rfloor-1\ge s_2(j)$ for $H\ge6$. [Previous finite transfer and independent binary check](../residues/SingleEndpoint.md)

For $H\ge3M-3$ and $p\le2M-3$ one has $H-M\ge p$, so $d_p\ge2$. The union bound gives complement measure at most $M\sum_{p\le2M-3}p^{-d_p}$. For $p<\sqrt H$ the exponent is at least $\lfloor\sqrt H\rfloor$. For $\sqrt H\le p\le H/3$ it is at least three, and for the remaining primes it is at least two. Chebyshev's prime count and partial summation give $\sum_{p>Y}p^{-s}\ll_s Y^{1-s}/\log Y$ for fixed $s>1$. All three pieces together give $O(1/\log H)$. Independently, when $2M\le H$, monotonicity of $\log p/p$ for $p\ge3$ gives the bound $M\pi(2M)\exp(-H\log(2M)/(4M))$.

The exact density is computed by retaining the disjoint maximal forbidden cylinders within each prime and multiplying their complement densities across primes. On the coordinate $n-1/2$ the forbidden residue is literally $u$, making all within-prime overlaps decidable by divisibility of $u-v$.

| Descending width $H$ | Top width $M$ | Periodic allowed density |
|---:|---:|---:|
| 19 | 7 | $3522961408/3781960875=0.931517\ldots$ |
| 19 | 19 | $88125784064/2194553994633=0.0401565\ldots$ |
| 55 | 19 | $0.9705813\ldots$ |
| 57 | 19 | $0.9757856\ldots$ |
| 100 | 19 | $0.9997048\ldots$ |

The script prints the exact fractions also in the last three rows. These fractions concern the explicit forced-anchor test, with a different period from the previously optimized width-19 cylinder filter. [Exact integer calculations](band.py)

## The period cost of certifying every top site

Call a residue class locally certified if at *each prime* every integer in the class satisfying that particular prime's descending test passes every target test at that prime. The numerical optimum below is for this local notion. A failure at one prime can be made compatible with prescribed congruences and passing descending checks at any finite set of other primes by inserting sparse high base-$p$ digits. [Finite local persistence proof](../residues/SingleEndpoint.md)

Fix $M=\lfloor\lambda H\rfloor$ with $0<\lambda\le1/3$. A periodic set of proportion tending to one can be locally certified with log period $(4+o(1))M$. No locally certified set of proportion bounded below by a positive constant admits a smaller leading coefficient. To see the upper bound put $Y=H/\sqrt{\log H}$. At $p\le Y$, take $e_p=\lceil\log_p H^2\rceil$. This is at most $d_p$, since $\lfloor H/p\rfloor\log p\ge(H/2)(\log Y)/Y>2\log H$ for large $H$. Omitting all potentially obstructing anchor classes at those depths costs at most $M\pi(Y)/H^2$ in proportion and at most $2\log H\,\pi(Y)+\vartheta(Y)=o(H)$ in log period. At $Y<p\le2M-3$, take depth two. Its total loss is $O(M/(Y\log Y))=o(1)$ and its log period is at most $(4+o(1))M$ by the prime number theorem.

For the lower bound, fix $\epsilon>0$ and $\epsilon M<p<(2-\epsilon)M$. An order-$p$ cylinder is unsafe for each $n\bmod p$ represented by $n=(p^T+2u+1)/2$ with $0\le u<\min((p-1)/2,M-(p+1)/2)$. Indeed $j=u+(p+1)/2<M$ gives $n-j=(p^T-p)/2$ divisible by $p$ with zero carries, while the endpoint carry tends to infinity and its descending valuations stabilize for fixed $H$. These are at least $c_\epsilon p$ distinct forbidden residues for large $H$. CRT then permits only $O_{\epsilon,\delta}(1)$ such primes with period exponent at most one if locally certified proportion is at least $\delta>0$. Therefore $\log P\ge2\sum_{\epsilon M<p<(2-\epsilon)M}\log p-O_{\epsilon,\delta}(\log H)\ge(4-4\epsilon-o(1))M$. Let $\epsilon\downarrow0$.

The leading scale changes at $\lambda>1/3$. Put $l=\max(1/2,1-\lambda)$, $r=2\lambda$. The elementary local argument gives a sharp log-period cost $(r-l+o(1))H\log H/\log2$ for near-full certified classes; the same lower bound holds for fixed positive certified proportion. For primes with $p/H$ in a compact inner interval of $(l,r)$ there are $\gg_\lambda p$ offsets $\max(H-p,(p+1)/2)\le j<\min(M,p)$. The implied constant may also depend on the inner interval. At such $j$, $x=n-j=pw$ is the unique multiple of $p$ in the descending window. Choose the $e-1$ lower digits of $w$ to be at most $(p-1)/2$, with units nonzero; append zero higher digits. At depth $e=1$ choose $w=1$. If needed, add an isolated higher digit one to make $n\ge H$. Then $v_p(x)=1$, $\kappa_p(x)=0$, and the units digit $j$ of $n$ supplies the one descending copy of $p$. Thus an absolute fraction $\gg_\lambda 2^{-e_p}$ of the residues at this prime are unsafe at depth $e_p$, uniformly in the depth. Positive certified proportion forces $\sum_{p}2^{-e_p}=O_{\lambda,\delta}(1)$ on every such compact inner interval. Jensen's inequality gives mean depth at least $\log_2(H/\log H)-O_{\lambda,\delta}(1)$. Use PNT, then exhaust $(l,r)$.

For the matching upper bound use the previous small-prime construction. Above $Y$ use two levels for positions at which $D_H$ has another multiple of $p$, and use no filter at a position $j<p/2$ when $p\mid n-j$ (adding $j$ to a multiple of $p$ preserves the indicators at all powers). The remaining positions require $p>\max(H/2,H-M)$ up to an endpoint rounding, and $p<2M$. On these primes use $e=\lceil\log_2 H\rceil+1$. For each $j<M$ forbid $p^2\mid n-j$ and, at a simple hit, forbid having no carry among the first $e-1$ digits of $(n-j)/p$. The per-prime loss is at most $M/p^2+(M/p)((p+1)/(2p))^{e-1}=O_\lambda(1/H)$ throughout this interval. Its full loss is $O_\lambda(1/\log H)$. The interval supplies the asserted leading log-period by PNT; all other costs are $O(H)$. In particular the forced-power anchor test alone has too many exclusions above $\lambda=1/3$: on an inner interval of $(2/3,\min(1,2\lambda))$, its mandatory depth is one on a positive fraction of classes and its allowed measure falls exponentially in $H/\log H$.

## Alignment over a moving band and one-run extraction

For a positive width $M$ let $e_p(M)$ be the least nonnegative exponent with $p^{e_p(M)}+(p-1)/2\ge M$ at odd $p$. The midpoint congruence $p^{e_p(M)}\mid2n+1$ guarantees every top-$M$ $p$-test on a descending witness. This follows by comparing doubling before and after subtracting $j<p^{e_p(M)}$ at the levels above that modulus. The remaining potentially incongruent $j$ in the short interval $p^{e_p(M)}\le j<M$ are misses at $p$. [Detailed proof](../residues/SingleEndpoint.md)

Put $w(z)=2^{1-\lfloor1/z\rfloor}$ on $0<z\le1$. The fraction of bad sites in the top $M$ is at most

$$
 \sum_{\substack{3\le p\le M\\p\text{ unprotected}}}
       \frac{w(\log p/\log M)}p+o(1).
$$

Here a prime can be declared protected by its midpoint congruence, by the weaker absence of a permitted anchor, or by any other verified implication at the sites. This bound is uniform in the translated endpoint and the selected set of primes. For fixed $p$, first truncate $v_p(x)$ and use the frequency of forced carries in a long uniform low digit block to bound its exceptional count by $o(M)$ uniformly over translations. Above a fixed $P$, repeated hits cost at most $M\sum_{p>P}p^{-2}+\pi(2M)$, and $M<p\le2M$ costs $o(M)$. At a simple failure $x=pv$, every digit of $v$ is at most $(p-1)/2$. In band $M^{1/(h+1)}<p\le M^{1/h}$ its interval has length $M/p+O(1)$. Complete the low $h-1$ digits modulo $p^{h-1}$. On each fixed band away from its endpoints the block remainder is $o(M/p)$, giving $(2^{1-h}+o(1))M/p$ per prime. Trimming a fixed endpoint strip costs at most its vanishing prime harmonic mass when the strip width tends to zero. Uniformly on every full band the cost is at most $3(M/p)(2/3)^{h-1}$. Their prime harmonic masses are bounded absolutely, so the omitted high-$h$ tail tends to zero geometrically. All estimates bound each subset by the complete nonnegative incidence error before taking limits. [Earlier translated-window count](../../CrowdedGrowingWindows.md)

Consequently alignment for $A<p\le B$, with $\log A=o(\log H)$ and $\log B/\log H\to1$, yields $H-o(H)$ self-sites. For **one run** the upper band can be far shorter: inspect only $M=\min(H,\lfloor B\rfloor)$ sites and use the automatic $o(M)$ bound for $M<p\le2M$. If $M\to\infty$ and $\log A=o(\log M)$, the top $M$ include $M-o(M)$ successes. This includes $B=H^b$ for every fixed $b>0$ and some $b(H)\downarrow0$. A run of any prescribed length $L$ already follows if the limsup of the displayed weighted sum is $<1/L$, since no such run would require at least $\lfloor M/L\rfloor$ failures.

At $L=19$ the modest fixed ratio $\limsup\log A/\log M\le509/2000=0.2545$ suffices when the rest up to $M$ is protected. Write $T(4)=\sum_{h\ge4}2^{1-h}\log(1+1/h)$. The exact rational Taylor bound in the script gives $0.04786658<T(4)<0.04787248$. The additional band up to $a\in[1/4,1/3]$ costs $\tfrac14\log(4a)$, under $0.0045$ for $a=0.2545$. Their sum is $<1/19$. The cutoff of this weighted union estimate is $\tfrac14\exp(4(1/19-T(4)))$. This numerical cutoff measures the method's budget, without asserting an arithmetic impossibility beyond it.

## Effective finite half-anchor counts

Suppose $R=p^{d_p}>2M$. If failures exist at $p$, their anchors in $[0,M)$ are unique since their differences must vanish modulo $R$. Write $j=u+1+b$ at one of them. At all levels $p^k\le R$, reflection in $(p^k-1)/2$ preserves both halves of the residue interval. It follows that $v_p(n-j)=v_p(2b+1)$ and $\kappa_p(n-j)\ge\kappa_p(b)$, since $2b+1<2M<R$. Thus the number of bad sites from this prime is at most

$$
 E_p(M)=\#\{0\le b<M:\kappa_p(b)<v_p(2b+1)\}.
$$

This includes repeated prime powers and needs no averaging in the height of $n$. If $p^e\mid2n+1$, the anchor is $-1\bmod p^{\min(e,d_p)}$. Therefore $E_p(\max(0,M-p^{\min(e,d_p)}))$ is a valid smaller bound even at partial depth. The exact DP writes $2b+1=p^t(2v+1)$ with $p\nmid2v+1$. The low $t$ digits of $b$ are half digits and generate no carry. Count $0\le v\le (M-1-(p^t-1)/2)/p^t$ with $\kappa_p(v)<t$ and a permitted units digit. The script directly counts base-$p$ words with incoming-carry and bound states and cross-checks against Legendre's formula.

For the table assume every odd $A<p\le 2M-3$ is protected at width $M$, and $H\ge M$. Every omitted odd prime $p\le A$ has $p^{\lfloor M/p\rfloor}>2M$ in these cases. If the total bound is $D$, some run has length at least $\lfloor M/(D+1)\rfloor$.

| $M$ | Largest unconstrained prime cutoff $A$ | Exact upper bound $\sum_{p\le A}E_p(M)$ | Guaranteed run |
|---:|---:|---:|---:|
| $10^9$ | 100 | 46,371,415 | 21 |
| $10^{12}$ | 1,000 | 52,430,066,840 | 19 |
| $10^{16}$ | 10,000 | 489,737,280,087,007 | 20 |

## The converse and the construction gap

If #727 holds, take a squared rising witness $W_T(a)^2\mid C(a)$ at length $T$. The exact recurrence gives $W_j(a)\mid C(a+j)$ for every $j\le T$. Hence every $a+j$ for $H\le j\le T$ is a width-$H$ descending endpoint. For any fixed $H$ take $T\ge H+P_H$ to meet any nonempty union of classes mod $P_H$, even one prescribed class. Conversely, a cofinal supply of integer descending endpoints with run lengths tending to infinity gives #727 by the established equivalence between arbitrary self-runs and squared windows. This establishes equivalence of the stated sufficient **cofinal population hypothesis** with #727. A point of the profinite completion, a nonempty periodic filter, or its near-full ambient density supplies no integer satisfying the global descending premise. [Self-run equivalence](../../README.md)

At width 19, every fixed progression even contains a positive relative fraction of endpoints failing at the first site. Indeed primes $p>\sqrt{2X}$ dividing $n\in(X/2,X]$ give zero $p$-carries at $n$. Each such prime at most $X$ is unique when it occurs. On any fixed residue class modulo $Q$, the share of such $n$ tends to $\log2$: outside $p\mid Q$, count the simultaneous class modulo $Qp$, sum the $O(1)$ errors over $p$, and use Mertens. This shows what a congruence or profinite search alone cannot certify. At a successful integer every one of the 19 factors needs actual carries at its moving prime divisors. The earlier full $2^{63}$ search of the three specifically designated same-width families verified exclusion prime by prime. [Finite scan and certificates](../residue-search/README.md)
