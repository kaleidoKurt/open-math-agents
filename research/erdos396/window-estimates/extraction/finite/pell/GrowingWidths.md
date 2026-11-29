# Growing factorial windows on the Pell orbit

Let $\alpha=5+\sqrt{24}$, $\alpha^r=U_r+V_r\sqrt{24}$, $n_r=2+49V_{2r}^2$, $D_d(n)=\prod_{j<d}(n-j)$ and $C(n)=\binom{2n}{n}$. All logarithms are natural. The indices $r$ parametrize an exponentially growing sequence of endpoints.

**Theorem.** Fix $0<\lambda<1/(4\log2)$ and $M>0$. Put $B=\log H$, $d=\lfloor\lambda B\rfloor$ and

$$
Y=M B\exp\!\left(\frac{\log B}{120\log\log B}\right).
$$

Uniformly in the progression $r=A+ht$, $0\le t<H$, $A\ge0$, $h\ge1$, with no prime $p\le Y$ dividing $h$, all but

$$
O_{\lambda,M}\!\left(H\exp(-c_{\lambda,M}B/\log B)\right)
$$

of the indices have $n_r\ge d$ and simultaneously satisfy

$$
v_p(D_d(n_r))\le v_p(C(n_r)),\qquad
2v_p(n_r!)\le v_p((2(n_r-d))!)
\quad\text{for every prime }p\le Y .
$$

Here $c_{\lambda,M}>0$. In particular, on a density-one set of positive indices $r$, one may take $d=\lfloor(\log r)/3\rfloor$ and the stated cutoff with $B=\log r$. The cutoff divided by the width tends to infinity. Primes above the cutoff remain in the original problems.

### Control of the periods

Let $z=z(p)$ be the least positive index with $p\mid V_z$, and $b_p=v_p(V_z)$. For $p>3$, $z\le (p+1)/2$ because the reduction of $\alpha$ belongs to the norm-one subgroup and $\alpha^{(p-(24/p))/2}=\pm1$. At 2 and 3 the ranks are 2 and 3. For $p\le Y$ we have uniformly

$$
b_p\log p=o(B).
$$

For $p\le\sqrt B$ use $b_p\log p\le z\log\alpha$. For the rest, Stewart's estimate applied to the primitive rank factor bounds this quantity by $O_\alpha(p(\log p)^2\exp(-\log p/(51.9\log\log p)))$. For $p\le Y$ its maximum is $o(B)$ since $1/120<1/51.9$ and $M$ is fixed. The application to this Lucas sequence and the exceptional small primes is detailed in the moving-prime argument. [Stewart, equation (5.4)](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/s11511-013-0105-y.pdf) · [Rank and valuation proof](moving/MovingCarries.md)

Fix $\epsilon>0$ small, to be chosen from $\lambda$. For each $p\le Y$, use

$$
J=\lfloor\epsilon B/\log p\rfloor,\qquad k=\lfloor(1-2\epsilon)B/\log p\rfloor,\qquad T=zp^J .
$$

Since $\log Y=O(\log B)$ these lengths tend uniformly to infinity. The order and period lemmas used in the fixed-width estimate give

$$
v_p(V_{4r})\le b_p+v_p(4)+v_p(r),\qquad
v_p(V_{2T})=b_p+v_p(2)+J .
$$

Discard $r=0$ and indices with $n_r<d$. There are $O(d+1)$ such indices by strict increase. The indices with $v_p(V_{4r})\ge J$ cost $O(Hp^{b_p+v_p(4)-J}+1)=H^{1-\epsilon+o(1)}$. The constants and the $o(1)$ are uniform over the primes and progressions in the theorem. [Kernel-checked order and period lemmas](lean/EqualWidthPell.lean)

Partition the parameter $t$ modulo $T$. In each regular part, the upper digits of $n_r$ permute in successive blocks above position $c=v_p(49)+v_p(V_{4s})+v_p(V_{2T})$, where $s$ is its first retained index. They also permute after subtracting $d$. Here $c\le2J+b_p+v_p(98)$ because $p\nmid h$. A congruence $n_r\equiv i\pmod{p^{c+J}}$ occupies at most one class modulo $p^J$ within the part. Discarding these indices for all $i<d$ costs $O(d(Hp^{-J}+T))$. Removing the largest valuation of a window term bounds the sum of the others by $v_p((d-1)!)$. Off the discarded indices the total demand $w=v_p(D_d(n_r))$ consequently satisfies

$$
\frac{2w\log p}{B}\le 6\epsilon+\frac{2\lambda\log p}{p-1}+o(1).
$$

This uses $v_p((d-1)!)\le d/(p-1)$. The square at $p$ needs $2w$ carries in $n_r-d$, and the ordinary condition needs $w$ carries in $n_r$. [Permutation on arbitrary progressions](lean/SquareDigits.lean) · [Full fixed-width counting argument](EqualWidths.md)

### Carries in a uniform digit block

At 2 each digit equal to 1 forces a carry. At $p\ge5$ each digit at least $(p+1)/2$ forces a carry, with probability at least $2/5$. At 3 partition the $k$ digits into disjoint triples. Count the digits equal to 2, and also count each 1 immediately preceded inside its triple by a 2 in the less significant position. All these positions force distinct carries. Their expected number per triple is $1+2/9$. The triples are independent, and each count belongs to $[0,3]$. The mean per digit, apart from at most two leftover positions, is $11/27$.

Put $m_2=1/2$, $m_3=11/27$ and $m_p=2/5$ for $p\ge5$. There is a positive margin in

$$
\frac{2\lambda\log p}{p-1}<m_p
$$

uniformly over the primes. At 2 this is the hypothesis on $\lambda$. At 3 use $3^{27}<2^{44}$, and for $p\ge5$ use the decrease of $\log p/(p-1)$ and $5^5<2^{16}$. Thus one can choose $\epsilon,\eta>0$ so that $2w<(m_p-\eta)k$ for all sufficiently large $H$. Hoeffding's inequality on the binary or large-prime digits, or on the independent ternary triples, shows that a complete $p^k$ block misses this threshold on a fraction at most $O_\lambda(\exp(-c_\lambda k))$. This applies to each of the two required translates. There are at most $T$ incomplete blocks per prime. [Hoeffding, Theorem 2](https://doi.org/10.1080/01621459.1963.10500830)

Summing the earlier exclusions and the incomplete-block errors over $p\le Y$ costs $H^{1-\epsilon+o(1)}$, since $Tp^k\le z H^{1-\epsilon}$ and $Y,d,z=H^{o(1)}$. The remaining error is bounded by $O_\lambda(YH\exp(-c'_\lambda B/\log Y))$, which gives the theorem.

For the assertion with $B=\log r$, use dyadic intervals $(H,2H]$, increase $\lambda$ slightly within the permitted range, and enlarge $M$ by a fixed factor. Both local conditions at a larger width imply the corresponding conditions at a smaller width, by divisibility of the window products and monotonicity of the factorial at the lower endpoint. Dyadic summation gives density one. For any fixed positive step, its progression also has relative density one.
