# A height condition converting descending witnesses into factorial squares

Write $C(n)=\binom{2n}{n}$, $D_K(n)=\prod_{h=0}^{K-1}(n-h)$, and $W_L(a)=\prod_{i=1}^L(a+i)$. All logarithms are natural.

**Theorem.** Suppose some sequence of positive widths $K_s\to\infty$ and endpoints $n_s$ satisfies $D_{K_s}(n_s)\mid C(n_s)$ and

$$
H=\liminf_s\frac{\log n_s}{K_s}<\infty.
$$

Then for every fixed $L$ there are infinitely many $a$ for which $(a+L)!^2\mid(2a)!$. More precisely, on a single subsequence independent of $L$, the shifts $t\ge L$ for which $W_L(n_s-t)^2\mid C(n_s-t)$ eventually have natural density one. This gives the full infinitude in Erdős #727 under a quantitative hypothesis on one family of #396 witnesses.

### Each residual valuation has a definite height cost

First take a subsequence realizing $H$, then the simultaneous profinite and valuation subsequence of [SubwindowExtraction.md](SubwindowExtraction.md). A singular prime is an odd $p$ with $n_s\to j_p+1/2$ in $\mathbb Z_p$ for a fixed nonnegative integer $j_p$. Its anchor is unique. Fix one such prime, put $j=j_p$, $x_s=n_s-j-1$, and $e_{p,s}=v_p(2n_s-2j-1)$. For all sufficiently large $s$,

$$
v_p C(n_s)=v_p C(x_s)+e_{p,s}+v_p(j!)-v_p((2j+1)!!).
\tag{1}
$$

Indeed $C(x+j+1)/C(x)=2^{j+1}\prod_{k=1}^{j+1}(2x+2k-1)/(x+k)$. The first numerator factor is $2x+1$. All the other numerator factors and every denominator factor specialize at $x=-1/2$ to nonzero values, respectively $2(k-1)$ and $(2k-1)/2$. Their valuations therefore stabilize. This includes $j=0$.

The endpoint satisfies $n_s\ge K_s$, since otherwise the descending factorial would be zero. Thus $K_s!\mid D_{K_s}(n_s)\mid C(n_s)$. Legendre's formula gives $v_p(K_s!)/K_s\to1/(p-1)$. By (1), each singular prime at which $v_p C(x_s)=o(K_s)$ satisfies

$$
\liminf_s \frac{e_{p,s}}{K_s}\ge\frac1{p-1}.
\tag{2}
$$

### Several different anchors share one height bound

For any nonempty **fixed finite** set $S$ of singular primes and any $\varepsilon>0$,

$$
\prod_{p\in S}p^{e_{p,s}}\ll_{S,(j_p),\varepsilon} n_s^{1+\varepsilon}.
\tag{3}
$$

To see this, form $f(X)=\prod_{j\in\{j_p:p\in S\}}(2X-2j-1)$, taking each distinct anchor once. The left side of (3) divides the $S$-part of $f(n_s)$. For $d=\deg f\ge2$, this squarefree integral polynomial satisfies $[f(n)]_S\ll_{f,S,\varepsilon}|f(n)|^{(1+\varepsilon)/d}$. Since $|f(n)|\ll_f n^d$, (3) follows. At $d=1$, ordinary divisibility gives (3) directly. The cited theorem is ineffective. It gives no uniform numerical threshold as $S$ grows. [Bugeaud, Evertse and Győry, Theorem 2.1(i)](https://arxiv.org/html/1708.08290#S2.SS1)

Ordinary divisibility alone, applied to the product with $d$ different anchors, only gives $O_f(n_s^d)$. The exponent in (3) is what makes the conclusion independent of the number of anchors.

Let $E$ be the singular primes with sublinear residual valuation as in (2). Divide the logarithm of (3) by $K_s$ and let $s\to\infty$ for each fixed finite $S\subset E$. Then let $\varepsilon\downarrow0$ and exhaust $E$. The result is

$$
\boxed{\displaystyle\sum_{p\in E}\frac{\log p}{p-1}\le H.}
\tag{4}
$$

Even for general singular primes, the same finite-set bound holds upon replacing $1/(p-1)$ in each summand by $\max(0,1/(p-1)-\limsup_s v_pC(x_s)/K_s)$, with value zero for an infinite limsup. It follows directly by (1) and nonnegativity of $e_{p,s}$.

### Obtaining the factorial square

In particular (4) holds for $E_0$, the singular primes with eventual zero residual valuation. Its reciprocal prime sum converges, with tail at primes $p>P>1$ bounded by $H/\log P$. In fact $\pi_{E_0}(x)=o(x/\log x)$, since $\log p/(p-1)\ge\log x/(x-1)$ for $p\le x$, and the weighted tail after any fixed threshold tends to zero as that threshold increases.

Here is the shift argument in brief. At any fixed $t\ge L$, only finitely many primes can eventually obstruct the square. An odd obstructing prime must be singular with $j_p<t$. For $b=t-j_p-1$, the failure is exactly

$$
2v_p\!\left(\prod_{i=1}^{L}|2b-2i+1|\right)>c_p+v_p C(b),
\qquad c_p=\lim_s v_p C(n_s-j_p-1).
$$

This is the rational binomial recurrence under reflection. Each fixed prime fails on a density-zero set of shifts, by the elementary digit-counting argument in the companion note. For $p>2L$, a hit of valuation one already gives a carry at $b$, so it passes whenever $c_p\ge1$. For shifts $t\le T$ and $p>P>2L$, all repeated hits cost at most $LT\sum_{p>P}p^{-2}+L\pi(2T+2L)$. Simple remaining failures cost at most $LT\sum_{p\in E_0,p>P}p^{-1}+L\pi(2T+2L)$, because each is in one of $L$ residue classes and its prime divides a nonzero integer of size at most $2T+2L$. After normalizing, let $T\to\infty$ and then $P\to\infty$. This proves density one of good shifts. For any one good shift, $a_s=n_s-t\to\infty$. Multiplying the square divisibility by $(a_s!)^2$ proves the theorem. [Full fixed-shift and density proof](SubwindowExtraction.md)

**Contrapositive.** If #396 holds and #727 fails, every sequence of witnesses with widths tending to infinity has $\log n_s/K_s\to\infty$. In particular, for the least descending endpoint $w(K)$, $w(K)^{1/K}\to\infty$. Bare #396 supplies no upper bound of this type.

### A simultaneous bounded-valuation consequence without a height assumption

Suppose #396 holds and #727 fails. Take any sequence of successful descending witnesses of unbounded widths and take the profinite and valuation limits above. The shift argument forces $\sum_{p\in E_0}1/p=\infty$. For any nonempty fixed finite $S\subset E_0$, choose a single integer $t>\max_{p\in S}j_p$. For all sufficiently large $s$, simultaneously for every $p\in S$,

$$
v_p C(n_s-t)=v_p C(t-j_p-1).
\tag{5}
$$

Indeed the quotient $C(x-b)/C(x)$ at $x=-1/2$ is $C(b)/16^b$, a nonzero rational. Its $p$-valuation stabilizes, and $v_p C(x_s)=0$ eventually at each of the finitely many primes. Hence infinitely many integers realize the same entire vector of valuations, in particular the same bounded $S$-part. The right side of (5) depends on the anchors. If the anchors in $S$ coincide at $j$, then $t=j+1$ makes every valuation zero. For arbitrary anchors a common zero would require a further simultaneous digit argument. The primes in $E_0$ are chosen by the descending sequence and need not include any prescribed triple.

Erdős, Graham, Ruzsa and Straus give simultaneous exact avoidance for two prescribed odd primes. Bloom and Croot's Corollary 1 gives an $S$-part at most $n^\varepsilon$ infinitely often for any fixed number of sufficiently large prescribed primes. Neither result controls the size of descending witnesses in #396. Formula (5) is a conditional bounded-valuation result on a witness-selected set of primes. [Erdős–Graham–Ruzsa–Straus, 1975](https://users.renyi.hu/~p_erdos/1975-27.pdf) · [Bloom–Croot, Corollary 1](https://arxiv.org/html/2509.02835)

### Exact joint coprimality far above the digit-counting threshold

**Theorem.** If #396 holds and #727 fails, then for every $A>0$ there is a fixed finite set $S$ of odd primes exceeding $A$ for which

$$
\sum_{p\in S}\frac{\log(2p/(p+1))}{\log p}>A,
\qquad \gcd\!\left(C(m),\prod_{p\in S}p\right)=1
\quad\text{for infinitely many }m.
\tag{6}
$$

In fact there is a constant $c_L>0$ and arbitrarily large $Y$ for which one may choose $S\subseteq[Y,2Y]$ containing at least $c_L Y/\log Y$ primes. The width $L$ is any one that fails the infinitude assertion in #727.

**Many singular primes with moderately sized anchors.** Fix this $L$. Every fixed shift $t\ge L$ fails the limiting criterion, since a single good shift would supply infinitely many starts. Fix a large integer $H$ depending only on $L$. For large $T$, at least $T/2$ shifts up to $T$ have a simple obstruction at some

$$
p\in E_0,\quad T^{1/H}<p\le 2T+2L,\quad j_p<T.
\tag{7}
$$

To verify this estimate, first remove fixed and repeated-prime failures as above. For each remaining simple obstruction there is a unique coordinate at $p>2L$. With $b=t-j_p-1$, it has $b=(p+2i-1)/2+pd$, $1\le i\le L$, $0\le d\le T/p$. The units digit already forces one carry. A failure with squared demand two therefore has no second carry. In particular all digits of $d$ are at most $(p-1)/2$. If $T^{1/(h+1)}<p\le T^{1/h}$, covering $0\le d\le T/p$ by full blocks of length $p^{h-1}$ costs at most $2(T/p^h)((p+1)/2)^{h-1}$ per coordinate. The ratio to $T/p$ is at most $2(2/3)^{h-1}$. The reciprocal-prime mass of each band is bounded by an absolute constant since its upper endpoint is at most the square of its lower endpoint, and Mertens' estimate bounds $\sum_{y<p\le y^2}1/p$ uniformly for $y\ge2$. A band starting below 2 contains no odd prime when its upper endpoint is below 3, and otherwise contributes at most a constant. Summing $h\ge H$ costs $O(LT(2/3)^{H-1})$. Choose $H$ once so that this is less than $T/4$. Fixed and repeated failures have density zero, proving (7).

Call the prime set (7) $P_T$. Each prime accounts for at most $L(T/p+1)$ elementary residue hits, and $\pi(2T+2L)=o(T)$. It follows that $\sum_{p\in P_T}1/p\ge1/(3L)$ for large $T$. Also $\#P_T\gg_L T^{1/H}$, simply by the upper bound on the number of hits of one prime.

**A second average creates a common shift.** Put $h=H+1$ and $C_0=2^{h+2}$. For $p\in P_T$, $p^h>C_0T$ for all sufficiently large $T$. In any initial interval of integers $[0,B)$ with $B\le p^h$, at least $B/2^h$ values have $v_pC(b)=0$. Indeed, replace each of the $h$ base-$p$ digits $d$ of an input by $\lfloor d/2\rfloor$. The resulting integer is at most the input, has every digit at most $(p-1)/2$, and has at most $2^h$ preimages.

Let $u$ range over the integers $T+1\le u\le C_0T$. For each $p$, the corresponding interval $b=u-j_p-1$ begins between 0 and $T$, and its right endpoint plus one is $C_0T-j_p\ge(C_0-1)T$. Removing at most $T$ values from the initial interval proves that at least $((C_0-1)/2^h-1)T$ choices of $u$ have $v_p C(u-j_p-1)=0$. Thus a fixed positive fraction $\eta_H$ of the common $u$-interval works for each prime. Averaging with weights $1/p$ gives one $u_T$ for which the primes satisfying that zero condition have reciprocal sum at least $\eta_H/(3L)$. Denote this finite set by $S_T$. Its size is $\gg_L T^{1/H}$. Since $u_T>\max j_p$, (5) now gives simultaneous exact coprimality along $m=n_s-u_T$ for all sufficiently large $s$. The chosen $T,u_T,S_T$ are fixed while $s\to\infty$.

For $p\in S_T$, the summand in (6) is at least $\log(3/2)/\log(2T+2L)$, proving arbitrarily large total. For the dyadic refinement, cover the range (7) by intervals $[2^q,2^{q+1})$. If every interval contained fewer than $c\,2^q/\log(2^q)$ primes from $S_T$, their total reciprocal mass would be at most $c\sum_q 1/(q\log 2)=O_H(c)$ since $q$ ranges between $(\log_2T)/H-O(1)$ and $\log_2T+O(1)$. Taking $c$ sufficiently small contradicts the lower bound. Restrict $S_T$ to the resulting band.

The independence heuristic predicts finiteness for fixed $S$ when the sum in (6) is greater than one. Even a universal finite upper bound on that sum for prime sets admitting infinitely many coprime central binomials would therefore imply #396 ⇒ #727. This implication needs no height assumption. The upper bound is a separate number-theoretic hypothesis. The selected primes can vary across different values of $A$, and (6) supplies no designated prime such as 3. [Croot, Mousavi and Schmidt, discussion surrounding (1)](https://arxiv.org/html/2201.11274)
