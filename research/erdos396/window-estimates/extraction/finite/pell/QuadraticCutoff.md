# A quadratic prime cutoff for factorial squares on the Pell orbit

Let $\alpha=5+\sqrt{24}$, $\alpha^r=U_r+V_r\sqrt{24}$ and $n_r=2+49V_{2r}^2$. For a prime $p$, an endpoint $n\ge d$ and a width $d$, the two tests are

$$
v_p(D_d(n))\le v_p\binom{2n}{n},\qquad
2v_p(n!)\le v_p((2(n-d))!),\qquad D_d(n)=\prod_{i=0}^{d-1}(n-i).
$$

**Fixed widths.** Put $B=\log r$ and $Y=B^2\log B/\log\log B$ for sufficiently large $r$. At every fixed width $d\ge1$ a positive lower density of indices pass both tests at every prime $p\le Y$. At widths $3\le d\le51$ this lower density is at least $e^{-\gamma_E}/2$, about $28.07\%$, where $\gamma_E$ is Euler's constant. At widths 1 and 2 the density is one. More generally let $k$ be the cardinality of

$$
I_d=\{\,\pm\ell:\ell\ge0,\quad 2+49V_\ell^2<d\,\}.
$$

Then the lower density is at least $(e^{-\gamma_E}/2)^k$.

**Growing widths.** Let $B=\log R$, $0<\lambda<1/(4\log 2)$ and $d=\lfloor\lambda B\rfloor$. For suitable positive constants $c,C$ and sufficiently large $R$, at least

$$
R\exp(-C\log B\,\log\log B)
$$

indices $R/2<r\le R$ pass both tests at every prime $p\le cB^2/(1+\log(d+2))$. In particular the width can grow like $(\log R)/3$ while the prime cutoff grows like $(\log R)^2/\log\log R$. An estimate for the remaining primes is required to obtain genuine witnesses for the original conjectures. [Original #396](https://www.erdosproblems.com/396) · [Original #727](https://www.erdosproblems.com/727)

## A bounded integer divisible by the smaller prime power

For $p>3$ let $z=z(p)$ be the least positive index with $p\mid V_z$, and put $b_p=v_p(V_z)$. In the quadratic algebra modulo $p$, the order $t_p$ of $\alpha$ satisfies $z\mid t_p\mid 2z\mid p-(24/p)$. Indeed $\alpha^z$ is a scalar of norm one, hence a sign. The norm-one group is cyclic of order $p-(24/p)$ and its only elements of order dividing two are signs. Also

$$
\alpha^{2z}-1=2\sqrt{24}\,\alpha^z V_z ,
$$

so $\alpha^{2z}\equiv1$ modulo $p^{b_p}$ coefficientwise. [Pell rank and lifting identities](supply/PellSupply.md)

For each $0\le j<d$ put $s_j=(96j-94)/49$ and choose a root $\beta_j$ with $\beta_j+\beta_j^{-1}=s_j$. Call the row independent if $\alpha^u\beta_j^v=1$ implies $u=v=0$ for integers $u,v$. At any occupied independent row $p\mid n_r-j$, with $p>24d+7$, put $e=v_p(n_r-j)$ and $D=1+\log(d+2)$. Then, with an absolute implied constant,

$$
\min(e,b_p)\log p\ \ll\ \sqrt{zD}+D. \tag{1}
$$

To prove (1), put $Z=\alpha^{4r}$ and $M=2z$. Consider the integers $a+4rb$ modulo $M$ for $0\le a\le\lceil\sqrt{MD}\rceil$ and $0\le b\le\lceil\sqrt{M/D}\rceil$. There are more than $M$ pairs, so two give the same residue. Subtracting them gives $u,v$, not both zero, with these respective absolute bounds and $M\mid u+4rv$. Since $\alpha^M\equiv1\pmod{p^{b_p}}$ and $\alpha$ is a unit, $\alpha^u Z^v\equiv1\pmod{p^{b_p}}$. The argument also covers negative exponents and the split quadratic algebra.

Define $S_0(X)=2$, $S_1(X)=X$ and $S_{h+1}(X)=XS_h(X)-S_{h-1}(X)$. These integer polynomials satisfy $S_h(w+w^{-1})=w^h+w^{-h}$. The Pell identity gives $Z+Z^{-1}=(96n_r-94)/49\equiv s_j\pmod{p^e}$. Taking traces in the preceding congruence gives the explicit integer

$$
0\ne 49^{|v|}\big(S_{|u|}(10)-S_{|v|}(s_j)\big)
\equiv0\pmod{p^{\min(e,b_p)}} . \tag{2}
$$

Indeed equality of the two rational traces would imply $\alpha^{|u|}=\beta_j^{|v|}$ or its inverse, contrary to independence. The denominator divides $49^{|v|}$ by the polynomial recurrence. Since both roots with trace $s_j$ have absolute value at most $1+|s_j|$, the logarithm of the absolute value in (2) is $O(1+|u|+D|v|)$. This proves (1). The rectangular choice of exponents accounts for the different heights of the two traces. [Exact integer checks](simultaneous_orders.py)

As a check of the prime-power argument itself, $z(523)=87$, $v_{523}(V_{87})=2$ and $n_{39}\equiv5720\pmod{523^2}$. The relation $(u,v)=(18,1)$ gives $18+4\cdot39=174$ and $v_{523}(49S_{18}(10)-(96\cdot5720-94))=2$. Equation (2) uses only $p>7$ and the occupied residue, so this larger offset tests it directly. At width 19 the complete period modulo $523^2$ has no occupied residue of order two except the square row. [Prime-power replay](simultaneous_orders.py)

## The dependent rows and their index shifts

If $j\not\equiv2\pmod{49}$ then $s_j$ is nonintegral, so $\beta_j$ is not an algebraic unit. It is multiplicatively independent of the unit $\alpha$. For $j=2+49a$, $a\ge0$, one has $s_j=2+96a$. At $a=0$, $\beta_j=1$ and $j=2$. For $a>0$ choose the real root $\beta_j>1$. Its quadratic field must equal $K=\mathbb Q(\sqrt6)$ if it is dependent with $\alpha$. Indeed the intersection of two different quadratic fields is $\mathbb Q$, whereas no nonzero power of the positive norm-one unit $\beta_j>1$ is rational. A rational root would be an integer unit and so is excluded here.

The positive norm-one units greater than one in $K$ are the positive powers of $\alpha=5+2\sqrt6$. The integer ring is $\mathbb Z[\sqrt6]$, and $5+2\sqrt6$ is the smallest such unit by examining $x^2-6y^2=1$ for $y=1,2$. Division by a suitable power reduces any other positive unit of norm one to $[1,\alpha)$. Thus in the dependent case $2U_m=s_j\equiv2\pmod{96}$. Since $U_{m+2}=49U_m+240V_m\equiv U_m\pmod{48}$, and $U_0=1,U_1=5$, $m=2\ell$ is even. Now $U_{2\ell}=1+48V_\ell^2$ yields exactly $j=2+49V_\ell^2$. The converse follows by the same identities. For sufficiently large $r$ the row has the exact factorization

$$
n_r-j=49(V_{2r}^2-V_\ell^2)=49V_{2r-\ell}V_{2r+\ell}. \tag{3}
$$

The second identity follows by expanding with $\alpha^{-1}=5-\sqrt{24}$. Thus a prime $p>7$ on any dependent row has $z(p)\mid 2r+i$ for some $i\in I_d$. The first three dependent offsets are $2,51,4902$.

## Independent rows and fixed widths

First work on $R/2<r\le R$ with $B=\log R$. The earlier moving-prime theorem handles, off $o(R)$ indices, the full ordinary test at every $p\le\exp(\sqrt B/100)$ with $b_p\log p\le B/512$. This range eventually contains every prime up to $Y$. We need only consider larger $b_p$. At the finitely many primes $p\le24d+7$ both tests already hold off a density-zero set. [Moving-prime theorem](moving/MovingCarries.md) · [Same-width comparison and finite primes](EqualWidths.md)

If $p>24d+7$ occupies a row $j\ne2$, then $p\nmid V_{4r}$. Otherwise $V_{4r}=2U_{2r}V_{2r}$ gives either $n_r\equiv2\pmod p$ or $24n_r+1=49U_{2r}^2\equiv0\pmod p$. Both alternatives contradict $n_r\equiv j\pmod p$ for this range of $p$. On each occupied index class modulo $z$, the digit positions of $n_r$ starting at $b_p$ permute in complete blocks of $p^h$ parameters. This follows from the distance lemma with step $z$ and $K=1$, since $(U_{2z},V_{2z})\equiv(1,0)\pmod p$ and $v_p(V_{2z})=b_p$. It holds even when $b_p$ is very large. [Exact distance law](lean/PellFinite.lean) · [Digit permutation](lean/SquareDigits.lean)

Take $h=\lfloor B/(4\log p)\rfloor$. If the one occupied row has demand $e\log p\le B/10000$, doubling $n_r$ supplies $e$ carries except on $O(R\exp(-c h)+z p^h)$ indices for this prime. A digit above half forces a carry, and the binomial lower tail on a complete block is exponentially small. For $p\le Y$ we have $h\gg B/\log B$, $p^h\le R^{1/4}$ and $z\le p+1$. The sum is $o(R)$.

If both $e\log p>B/10000$ and $b_p\log p>B/512$ on an independent row, (1) forces $z\gg_d B^2$. For a given $p$ and $j$, $Z=\alpha^{4r}$ solves a quadratic of fixed trace and norm modulo $p$. There are at most two solutions in the norm-one group. In the split algebra its first coordinate determines the inverse second coordinate. Thus there are at most $2\gcd(4,t_p)\le8$ classes of $r$ modulo $t_p$. Counting their members and summing over all $p\le Y$ costs

$$
O_d\big(R\pi(Y)/B^2+\pi(Y)\big)=o(R).
$$

The final estimate uses $\pi(Y)=O(B^2/\log\log B)$. It applies equally to any $Y=o(B^2\log B)$ in the same logarithmic range. This gives the independent-row assertion without a hypothesis on large prime factors of any Pell coefficient.

## A positive proportion for the dependent shifts

For each $i\in I_d$, let $H_i(r)$ be the part of $2r+i$ supported on primes up to $Y+1$, including their full powers. Suppose that all $H_i(r)\le B/(1024\log\alpha)$. If $p\le Y$ divides (3), then $z(p)\mid H_i(r)$ because $z(p)\le p+1$. Thus $b_p\log p\le\log V_{z(p)}\le z(p)\log\alpha\le B/1024$. The moving-prime theorem handles all such $p$ outside its single density-zero exceptional set.

Here is an elementary joint count for these smooth parts. For fixed distinct integer shifts $i$, the quantities $\log H_i(r)/\log Y$ have asymptotically independent distributions on $(R/2,R]$ when $Y$ is as above. To see this, first omit fixed primes dividing twice a difference, and replace each remaining $v_q(2r+i)$ by the indicator of $q\mid2r+i$. The expected omitted logarithmic weight is $O_d(1)+o(1)$ before division by $\log Y$. Indeed higher powers have mean contribution bounded by a constant times $\sum_q\log q/(q(q-1))$, with floor errors $O_d(Y\log R/R)$. The finitely many bad primes have bounded mean valuations. Using $Y+1$ in place of $Y$ has the same limit.

For fixed nonnegative Laplace variables $t_i$ let $w_{iq}=1-\exp(-t_i\log q/\log Y)$. For each good prime the root classes of the linear forms are distinct, so the contribution to the transform equals $1-\sum_i w_{iq}\mathbf 1_{q\mid2r+i}$. Apply both Bonferroni truncations to the product at fixed consecutive depths. For each depth $h$, CRT replaces its joint probabilities by products of $1/q$, with total floor error $O_d((kY)^h/R)$. The limiting truncation errors tend to zero as $h\to\infty$ since $\sum_{q\le Y}\sum_i w_{iq}/q=O_{\boldsymbol t}(1)$, and the order-$h$ contribution is bounded by the $h$th exponential-series coefficient. Thus the transform differs by $o(1)$ from the product of $1-\sum_i w_{iq}/q$ over the good primes. After taking logarithms, the quadratic errors tend to zero by dominated convergence against $\sum q^{-2}$. Partial summation with the prime number theorem gives the limit

$$
\prod_{i\in I_d}\exp\!\left(\int_0^1\frac{e^{-t_i u}-1}{u}\,du\right).
$$

The product gives independence by the continuity theorem for Laplace transforms. Each marginal equals the limiting transform for the $Y$-smooth part of one uniformly sampled integer, by the same argument for that one form. For $0<x<1$ its distribution function is $e^{-\gamma_E}x$. Indeed an integer having smooth part $h\le Y^x$ is uniquely $hm$ with $m$ free of primes through $Y$. Uniformly for $h\le Y^x$, the proportion of such $m$ is $(e^{-\gamma_E}+o(1))/\log Y$ on the corresponding dyadic interval. This follows from Mertens' product and the two Bonferroni truncations at depths near $10\log\log Y$. Their reciprocal-sum tails are $o(1/\log Y)$ and their floor errors are $Y^{O(\log\log Y)}=R^{o(1)}$. Summing $1/h$ proves the marginal formula throughout $(0,1)$ and in particular its continuity at $1/2$. [Mertens' paper](https://doi.org/10.1515/crll.1874.78.46)

Since $\log(B/(1024\log\alpha))/\log Y\to1/2$, the proportion of indices satisfying all the smooth-part bounds tends to $(e^{-\gamma_E}/2)^k$. Remove the $o(R)$ exceptions already counted. For $p>2d$ the pointwise ordinary test is equivalent to the pointwise square test. The remaining finitely many primes satisfy the square test on a density-one set. This proves the lower bound on dyadic intervals and hence for lower natural density. Replacing $B=\log R$ by $\log r$ in the displayed cutoff follows by monotonicity for sufficiently large $r$. [Exact large-prime comparison](EqualWidths.md)

## Many indices when the width grows

Now take $d=\lfloor\lambda B\rfloor$. The logarithmic-width theorem supplies both tests up to any fixed multiple of $B$ off $O_\lambda(R\exp(-c_\lambda B/\log B))$ indices on this dyadic interval. Apply that theorem at interval length $R/2$ and a slightly larger width coefficient still below $1/(4\log2)$. In particular these first tests cover $p\le C_0d$ for any fixed $C_0$. [Growing-width theorem](GrowingWidths.md)

Let $L$ be the largest $\ell$ with $2+49V_\ell^2<d$. For large $R$, $L=O(\log B)$, and the relevant shifts are all $|i|\le L$. Put $r_0=\lfloor L/2\rfloor+1$, $w=4L+12$ and

$$
Q=\prod_{q\le w,\ q\ {\rm prime}}q^{1+\lfloor\log_q w\rfloor},\qquad h_i=2r_0+i .
$$

Then $1\le h_i\le2L+2<w$ and $r=r_0+Qt$ gives $G_i(t)=(2r+i)/h_i=1+(2Q/h_i)t$, an integer congruent to 1 modulo every prime through $w$. Sieve these $k=2L+1$ forms to remove primes through $Y+1$, where $Y=c B^2/D$ and $c>0$ is a sufficiently small absolute constant. For $w<q\le Y+1$ the forms have precisely $k$ distinct roots modulo $q$ since $q$ divides neither $2Q$ nor a difference $i-i'$. Their Euler product is at least $\exp(-Ck\log\log Y)$ since $k/q<1/2$. Bonferroni at consecutive depths near $A k\log\log Y$ for a sufficiently large absolute $A$ gives a lower bound of half this product for large $R$, up to floor errors. Indeed the order-$h$ sum is at most $(k\sum_{q\le Y+1}1/q)^h/h!$, and the total floor error in the count is $(k(Y+1))^{O(k\log\log Y)}=\exp(O((\log B)^2\log\log B))$. As $\log Q=O(w\log w)$, the remaining count on $(R/2,R]$ is at least $R\exp(-C\log B\log\log B)$ after adjusting $C$.

At any surviving index, an occupied dependent row with $7<p\le Y$ has $z(p)\mid h_i$ for some $i$. Hence $p\mid V_{h_i}$ and $p\le V_{2L+2}\ll d$. The last inequality follows from $V_m=(\alpha^m-\alpha^{-m})/(2\sqrt{24})$ and $49V_L^2<d$. All such primes are already covered by the logarithmic-width estimate apart from its stated exceptional indices.

It remains to count failures from independent rows at $p>C_0d$, taking $C_0$ large enough that $p>24d+7$. There is at most one occupied row. The regular digit-permutation argument above works uniformly in $d$. If $b_p\log p>B/512$, then (1), $z\le p+1$ and $p\le c B^2/D$ imply $e\log p\le B/10000$ for sufficiently small $c$. If $b_p\log p\le B/512$, a valuation $v_p(n_r-j)\ge b_p+\lfloor h/32\rfloor$ occupies at most one residue class modulo $p^{\lfloor h/32\rfloor}$ in the regular parameter, with $h=\lfloor B/(4\log p)\rfloor$. Outside those classes the demand is at most $h/8$ for large $R$. A union bound over $d$ offsets and $z$ index classes costs at most $O(d R p^{-\lfloor h/32\rfloor}+d z)$ indices per prime. In either case the concentration bound for $h$ uniform digits provides the required carries, apart from $O(R\exp(-c_1 h)+z p^h)$ indices per prime.

Summing these errors through $Y$ costs $O_\lambda(R\exp(-c_2 B/\log B))$, because $d,Y,z$ are polynomial in $B$ and $p^h\le R^{1/4}$. This, together with the first-prime exceptions, is negligible compared with the sieve count. The equivalence of the two tests at $p>2d$ finishes the proof.
