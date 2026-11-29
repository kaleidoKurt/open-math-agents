# Ordinary witnesses and factorial squares at the same width

Write $\alpha=5+\sqrt{24}$, $\alpha^r=U_r+V_r\sqrt{24}$, $n_r=2+49V_{2r}^2$, $C(n)=\binom{2n}{n}$ and $D_d(n)=\prod_{i=0}^{d-1}(n-i)$. For $n\ge d$, call $D_d(n)\mid C(n)$ an ordinary witness of width $d$. The factorial-square test at this endpoint is $(n!)^2\mid (2(n-d))!$.

**Theorem.** Fix $d\ge1$. In $H$ indices $r=A+ht$, $0\le t<H$, $A\ge0$, $h\ge1$, suppose no prime $p\le2d$ divides $h$. With constants depending only on $d$, at most $O_d(H^{1-\delta_d})$ ordinary witnesses of width $d$ fail the factorial-square test of the **same** width. One may take

$$
\delta_d=\min\{1/40,1/(40\log(2d))\}.
$$

At $d=19$ one may take $\delta_{19}=1/40$. In particular, if for some $\epsilon>0$ arbitrarily long such progressions have at least $H^{39/40+\epsilon}$ genuine width-19 ordinary witnesses, there are infinitely many width-19 factorial squares. For each fixed $h$, including steps divisible by small primes, the bounds hold with a constant depending also on $h$. The earlier estimate permits fewer ordinary witnesses, at the cost of a threefold increase in their required width. [Width-57 to width-19 estimate](IndicesAndSquares.md)

**Growing primes.** For each fixed $d$, a density-one set of indices satisfies the actual factorial-square inequality

$$
2v_p(n_r!)\le v_p((2(n_r-d))!)
\quad\text{simultaneously for every prime}\quad
p\le B\exp\!\left(\frac{\log B}{120\log\log B}\right),\qquad B=\log r .
$$

Ordinary density here counts indices $r$. The assertion also has relative density one on every fixed positive-step progression. Primes above this growing cutoff can still obstruct either full divisibility condition. The infinitude of the complete ordinary or factorial-square witnesses at width 19 remains open.

## Comparing the two local tests

Set $m=n-d$, $W=D_d(n)$ and $O=\prod_{j=0}^{d-1}(2m+2j+1)$. Cancelling $(m!)^2$ shows that the factorial square is equivalent to $W^2\mid C(m)$, including prime by prime. The binomial recurrence gives

$$
W C(n)=2^d O C(m).
$$

Thus the square always implies ordinary divisibility. If $p>2d$ divides $W$, it divides one of $m+i+1$, $0\le i<d$. Twice this integer differs from each $2m+2j+1$ by a nonzero odd integer of absolute value at most $2d-1$. Consequently $p\nmid 2^d O$ and

$$
v_p(C(m))=v_p(W)+v_p(C(n)).
$$

It follows that $v_p(W)\le v_p(C(n))$ is equivalent to $2v_p(W)\le v_p(C(m))$. For $p\nmid W$ both tests hold. This compares the *full* exponents, including repeated large primes. The scalar recurrence and the corresponding comparison on intervals of integer endpoints build on Pomerance's rising-product argument, the earlier comparison of Plasma AI and @mijuny's first merged proof of the weighted transfer. The estimates below concern the exponentially growing Pell endpoints. [Weighted transfer](https://github.com/lefttosolve2/open-math-agents/pull/57180) · [Recurrence and large-prime lemmas](https://github.com/kaleidoKurt/open-math-agents/blob/f24cca77cdec9c4d9d137b2313f5db3031a47d75/research/erdos396/hypothesis-h/WindowTransfers.lean)

## The exceptional indices at one prime

Fix a prime $p\le2d$ and suppose $p\nmid h$. We prove that both local tests hold outside $O_{p,d}(H^{1-\delta_d})$ indices. This assertion requires no ordinary-witness assumption. The finitely many indices with $r=0$ or $n_r<d$ can be omitted at constant cost. Take

$$
L=\lfloor \log_p(H)/40\rfloor,\qquad k=\lfloor 9\log_p(H)/10\rfloor .
$$

All ensuing estimates are for sufficiently large $H$ depending only on $p,d$. A finite change to the constant covers all smaller $H$.

Choose a fixed $b>0$ with $p\mid V_b$ and put $T=bp^L$. Such a $b$ exists because the Pell matrix is invertible on the finite residue ring. If $p\mid V_s$ then $v_p(V_{sj})=v_p(V_s)+v_p(j)$ for positive $j$, including $p=2$. When $p\mid V_{4r}$, computing $v_p(V_{4br})$ in the two orders $b(4r)$ and $(4r)b$ gives

$$
v_p(V_{4r})\le v_p(V_b)+v_p(4)+v_p(r).
$$

The inequality holds as well when $p\nmid V_{4r}$. Thus $v_p(V_{4r})\ge L$ costs $O_p(Hp^{-L}+1)$ indices, uniformly in the starting point and the $p$-unit step. Put $c_0=v_p(49)+v_p(V_{2b})$. The same lifting identity gives $v_p(V_{2T})=L+v_p(V_{2b})$. Also $p^L\mid V_{Tj}$ for every $j$. The identities $U_{2s}=1+48V_s^2$ and $V_{2s}=2U_sV_s$ show that $(U_{2Tj},V_{2Tj})\equiv(1,0)\pmod{p^L}$. These order bounds and periods have a kernel-checked proof. [Lean proof](lean/EqualWidthPell.lean)

Partition the $t$ by their residue modulo $T$. If $s$ is the first retained index $r$ in a part, its remaining indices are $s+Thj$. The Pell addition law and the preceding period give $V_{4(s+Thj)}\equiv V_{4s}\pmod{p^L}$. Each part is singular throughout or regular throughout. On a regular part, $v_p(V_{4s})<L$. The endpoint difference identity gives, for $i<j$,

$$
v_p(n_{s+Thj}-n_{s+Thi})=c+v_p(j-i),\qquad
c=v_p(49)+v_p(V_{4s})+v_p(V_{2T})\le 2L+c_0.
$$

Here $v_p(h)=0$. The same distance identity holds after any fixed translation of the endpoints. The low $c$ digits are constant. Each successive full block of $p^u$ parameters therefore permutes all $u$-digit words immediately above those $c$ digits. Indeed two words coincide precisely when their parameters agree modulo $p^u$. The permutation holds for $n_{s+Thj}$ and for $n_{s+Thj}-d$. [Pell distance law](lean/PellFinite.lean) · [Kernel-checked digit permutation](lean/SquareDigits.lean)

For each $i<d$, the condition $v_p(n_r-i)\ge c+L$ costs at most one class of $j$ modulo $p^L$. If the low $c$ digits cannot give divisibility there are no such $j$. Summing over regular parts costs $O_d(Hp^{-L}+T)$ indices. Outside them, take an offset $i$ maximizing $v_p(n_r-i)$. For every other $\ell$, $v_p(n_r-\ell)\le v_p(i-\ell)$. Their sum is at most $v_p(i!(d-1-i)!)\le v_p((d-1)!)$. We have proved

$$
w=v_p(D_d(n_r))\le3L+c_0+v_p((d-1)!).
$$

An ordinary local failure now requires $v_p(C(n_r))<w$, and a square local failure requires $v_p(C(n_r-d))<2w$. By Kummer's theorem each digit at least $\lceil p/2\rceil$ in either argument forces a carry when doubling that argument. In each full block of $p^k$ parameters the number of such digits among the $k$ uniform digits has distribution $\operatorname{Bin}(k,\rho_p)$, where $\rho_2=1/2$ and $\rho_p=(p-1)/(2p)$ for odd $p$. For $H$ sufficiently large, $2w\le k/5$. Hoeffding's inequality bounds the fraction with at most $k/5$ such digits by $\exp(-2k(\rho_p-1/5)^2)$. There are at most $T$ incomplete blocks and a bounded number of initial discarded indices. Applying the estimate to the two translates and summing the preceding exceptions bounds the total by

$$
O_{p,d}\!\left(Hp^{-L}+T p^k+H\exp(-2k(\rho_p-1/5)^2)+1\right).
$$

The first two terms are $O_p(H^{39/40}+H^{37/40})$. The last saves a power $(9/5)(\rho_p-1/5)^2/\log p$. Since $\rho_p\ge1/3$, this is greater than $1/(40\log p)$. At width 19 it exceeds $1/40$ at each prime $p\le37$. For $p=2,3$ substitute directly, for $5\le p\le7$ use $\rho_p\ge2/5$, and for $11\le p\le37$ use $\rho_p\ge5/11$. This proves the estimates after summation over the finitely many small primes. For a fixed unrestricted step $h$, bound the count by the count in the enclosing interval of length $1+h(H-1)$ with unit step. [Hoeffding's inequality, Theorem 2](https://doi.org/10.1080/01621459.1963.10500830)

Finally, the previously proved moving-prime theorem gives the ordinary test simultaneously up to the displayed cutoff on a density-one set. For $p>2d$ the corresponding square test is equivalent at each index. Intersect with the density-one set for the remaining finitely many primes just established. A density-zero exceptional set remains of relative density zero on each fixed positive-density progression. [Moving-prime proof and Stewart's input](moving/MovingCarries.md)

## Independent finite checks

Direct products and factorials reproduce both local tests at every endpoint through 89 and every admissible width through 19. On the first 120 positive Pell indices, a separate calculation using Legendre's formula checks all 669 primes through 5,000. Exactly 2,988 tests have $p>38$ and $p\mid D_{19}(n_r)$, and all satisfy the valuation identity. The computation finds 12 individual small-prime tests where the ordinary inequality passes and the square inequality fails. Two occur at the first index, at 11 and 29. These counts concern individual prime tests. [Integer verifier](equal_widths.py) · [Lean replay](replay_lean.py)
