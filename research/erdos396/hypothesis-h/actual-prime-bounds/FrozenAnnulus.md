# Prime-power bounds and Kummer carries on the same polynomial progression

Let $C(m)=\binom{2m}{m}$. The public annulus theorem applies to $X=A t^R$, to the product $W=\prod_{j=1}^{w}(X-j)$, and to the binomial coefficient $C(X-1)$. For fixed integers $w\ge2,\ u\ge1$, it gives constants $A,R,M,K>0$. For every integer $Q\ge\max(A,2)$ there are at least $Q^M/4$ good parameters in $[\lfloor Q^M/2\rfloor,Q^M)$. Primes $p$ with $p^K\le X$ pay the full product there, and for every $p>w$ dividing $X-j$ one has $p^{u v_p(X-j)}\le X-j$. The proof chooses $M=256Rw,\ K=MR+1$. The final corollary was posted by the @Thunfischpirat team, using @pmaster's local count and @sobrien032 and collaborators' aligned family. The independent replay checked the exact eight-part file at SHA-256 9e36a69444bd9b4c079ad00b91874eeec17173482ae6dc44b775cbd5f669f33e. [Original board, notes 382534 and 383567](https://lefttosolve.com/api/desk/board?problem=Erdos396.erdos_396&since=382533) · [Public statement and eight proof installments](https://lefttosolve.com/api/desk/board?problem=Erdos396.erdos_396&since=383566)

The frozen cyclotomic pencil instead has $N(x)=[C_0(t_0+Vx)^D+c]/M_0$, sites $s_i(x)=N(x)+i,\ 1\le i\le L$, and $W(x)=\prod_i s_i(x)$. Each $s_i$ is an integer polynomial on the frozen progression. The descending test is $W\mid C(N+L)$. The rising square test is $W^2\mid C(N)$, equivalent to $((N+L)!)^2\mid(2N)!$. The public theorem does not itself restrict its parameter to this pencil. Its local digit argument does transfer, as follows. [Frozen-pencil construction](../formal/Certificate.lean)

**A necessary separation in the public construction.** Its precursor ensures both $w<At^R$ and the power-smoothness bound for every positive integer $t$. This forces $u\le R$, already using just the shift $d=1$. Take $t=(\max(A,w))!$, let $p$ divide $At^R-1>1$, and note that $p\nmid t$; hence $p>\max(A,w)$. With $s=t\bmod p$ we have $1\le s<p$, $p\mid As^R-1$ and $0<As^R-1<p^{R+1}$. Applying the uniform bound at $s$ gives $u\le R$. This refers to the actual all-parameter precursor. The positive-proportion corollary in isolation has a weaker quantifier. Its displayed construction takes $K=256wR^2+1$, so $K>u$ for every input. The two cutoffs cannot meet by increasing $u$ in that construction. The included Lean theorem proves the degree obstruction from the all-parameter hypothesis. The public eight-part proof and its application are external to this package. [Degree obstruction with its exact hypotheses](SmoothDegree.lean)

## An explicit bound for the lower end

Let $H\ge2$ be an integer and let $J$ count the distinct nonconstant irreducible factors of the sites over $\mathbb Q$. Put

$$
 E_H=\sum_{k\ge H}2^{1-k}\log(1+1/k)\le \frac{2^{2-H}}{H},\qquad H\ge2 .
$$

**Proposition.** On integer parameters $z\le x<z+T$, the upper limiting proportion on which some prime $p\le T^{1/H}$ fails either of the two tests above is at most $J E_H$, uniformly in $z\ge0$. More precisely one can take the supremum in $z$ before the upper limit in $T$, ignoring the finitely many initial parameters where a binomial input is negative. The fraction of exceptions therefore tends to zero as $H$ increases with the pencil fixed, taking the limit in $T$ first. The same statement holds for any integer polynomial $N$ with positive degree and positive leading coefficient for which $\prod_i(N+i)$ has no repeated factor over $\mathbb Q$.

**Fixed primes.** For each fixed $p$, failures have density zero in this interval. On $\mathbb Z_p$, the finitely many roots of $W,N', (N+L)'$ have Haar measure zero. At any other input $a$, $v_p(W)$ is locally constant. Write $e=v_p(N'(a))<\infty$. For $r>e$, the map on $a+p^r y$, after removing its constant and dividing by $p^{r+e}$, is a linear term with unit coefficient plus all higher terms divisible by $p$. This map induces a permutation modulo every $p^k$, by successive unique lifts. Both $N$ and $N+L$ thus send Haar measure on a sufficiently small ball to Haar measure on an image ball. Almost every image has infinitely many base-$p$ digits at least $\lceil p/2\rceil$. Consequently almost every input has finitely many low digits certifying both tests for this $p$, including double valuation at $N$. The union of those residue classes has Haar measure one. Approximation from below by a finite union of classes gives the ordinary density assertion. This also disposes of the finitely many primes dividing contents, leading coefficients, discriminants and pairwise resultants. For the pencil, the sites are separable since $C_0t^D+(c+M_0 i)$ has no common zero with its derivative, and different sites differ by nonzero constants.

**Simple roots and the cost of a failure.** Outside that fixed set and $p\le2L$, let $\nu(p)$ be the sum of the numbers of site roots modulo $p$. They are simple and disjoint. Given a root $a$ of $s_i$, the map $y\mapsto s_i(a+py)/p$ permutes residues modulo $p^m$ for every $m$. Its linear coefficient is a unit modulo $p$ and its higher coefficients are divisible by $p$. Repeated factors $p^2\mid W$ for $B<p\le T^{1/H}$ cost at most
$$
 \sum_{B<p\le T^{1/H}}\nu(p)(1/p^2+1/T)\ll_{N,L}1/B+T^{-1/2}.
$$
Take $B$ past the fixed exceptions and later to infinity.

For a simple occurrence $p\mid s_i$, if one of the first $m$ digits of $s_i/p$ is at least $(p+1)/2$, then $s_i\bmod p^\ell$ is in the upper half at some $2\le\ell\le m+1$. Its distance above the half threshold is at least $p/2$, and its distance below the next multiple is at least $p$, because it is a multiple of $p$. The mark survives both shifts to $N=s_i-i$ and $N+L=s_i+(L-i)$. At $N$ there is also the first-level mark $N\bmod p=p-i$. These marks pay $v_p(W)=1$ at $N+L$ and $2v_p(W)=2$ at $N$. Thus both failures are covered by **one** digit exception. Within each root its proportion modulo $p^{m+1}$ is at most $((p+1)/(2p))^m$.

**Summation.** In the band $T^{1/(k+1)}<p\le T^{1/k}$ take $m=k-1$. For a fixed $k$, restrict first to $p\le T^{1/k-\eta}$ with $0<\eta<1/(k(k+1))$. The complete-block estimate has factor $1+O(T^{-k\eta})$ uniformly, as each residue class modulo $p^k$ has at most $T/p^k+1$ representatives. The excluded edge costs at most $2\sum_{\rm edge}\nu(p)/p=O_{N,L,k}(\eta)+o(1)$. For fixed $0<a<b$,

$$
 \sum_{T^a<p\le T^b}\nu(p)/p \longrightarrow J\log(b/a).
$$

This follows by summing the irreducible-polynomial root Mertens theorem. Thus after taking $T\to\infty$ and then $\eta\to0$, the band's loss is at most $J2^{1-k}\log(1+1/k)$. [Kalmynin–Konyagin, Lemma 2](https://doi.org/10.4213/im9467e)

The infinitely many bands require a uniform tail bound before passage to the limit. Write $d=\deg W$. For $k\ge K_0$ the incomplete-block factor is at most two, $\nu(p)\le d$, and $(p+1)/(2p)\le2/3$. The published, kernel-checked harmonic estimate gives

$$
2d\sum_{p^{K_0}\le T}\frac{(2/3)^{\lfloor\log_p T\rfloor-1}}p\le 32d/K_0 .
$$

Send $K_0$ to infinity after the finite-band limits. All counts use the upper bound $T/q+1$ for a residue class modulo $q$ on an interval of length $T$, and the fixed-prime approximation likewise uses finite unions of residue classes. This proves the uniformity in the start. Alternatively, using $\nu(p)\le d$ throughout gives $dE_H$ using ordinary prime harmonic sums. [Public finite tail lemma, WindowPrimeTail.uniform](https://lefttosolve.com/api/desk/board?problem=Erdos396.erdos_396&since=383566)

## Saving almost one degree at the upper end, including prime powers

Let $g$ be the largest degree among the pencil's normalized irreducible rows. Rows belonging to different sites have different degrees because equality of $m_i\varphi(h)$ and $m_j\varphi(k)$ would imply $\gamma_i\mid\varphi(h)<\gamma_i$. Within a site the maximum occurs only at $h=\gamma_i$; increasing an odd divisor by a prime increases its totient strictly. Hence the top row $F\in\mathbb Z[x]$ is unique and every other row has degree at most $g-1$. For $L\ge2$, $g\ge2$. [Disjoint-degree lemma](RowDegrees.lean)

Fix $0<\epsilon<1$, set $a=1-\epsilon,\ b=1-\epsilon/2,\ U=1+\lfloor g/a\rfloor$ and $\delta=\log(b/a)/U>0$. The lower limiting proportion is at least $\delta$ for parameters $T\le x<2T$ with some prime $q\in(T^a,T^b]$ dividing $F(x)$ **exactly once**. Indeed, first counting each distinct $q\mid F(x)$ once regardless of its valuation, the mean number is $\log(b/a)+o(1)$. Summing the root count in each residue class costs $O_F(T^{b-1})$ after normalization. The exceptional incidences $q^2\mid F(x)$ have normalized count $O_F(\sum_{q>T^a}q^{-2}+T^{b-1})=o(1)$ by simple lifting modulo $q^2$. Each $x$ has at most $U$ distinct tags by $|F(x)|\ll T^g$. These three bounds yield the asserted lower proportion.

For every such $x$ and all moving primes $p$, even their **full powers** satisfy

$$
                  p^{v_p(W(x))}\ll T^{g-1+\epsilon}.
$$

Outside a fixed finite exceptional set a prime divides at most one normalized row. For $p\ne q$ in the top row its full power divides $F(x)/q$. For $p=q$ the full power is $q\le T^b$. The other rows have smaller degree. Constants in the original site factorization contribute only fixed primes. The same power bound includes **all fixed primes** after discarding $o(T)$ inputs. For each of them and any $\eta>0$, the event $p^{v_p(W)}>T^\eta$ has density tending to zero: bound it by $p^m\mid W$ for fixed $m$, take the limit in $T$, then send $m$ to infinity using that $W$ has finitely many zeros in $\mathbb Z_p$. The corresponding largest-prime exponent for a polynomial with a unique highest-degree irreducible factor is already a special case of Dartyge–Martin–Tenenbaum; the one-tag argument here provides an explicit lower bound for the limiting proportion on dyadic parameter intervals and retains the full-power conclusion. [Dartyge–Martin–Tenenbaum, Theorem 1.1](https://personal.math.ubc.ca/~gerg/papers/downloads/PVFLPF.pdf)

**Combined annulus.** For any fixed integer $H\ge2$, a lower limiting proportion at least $\delta-JE_H$ satisfies both the preceding upper bound and both small-prime divisibility tests. For example choose $H\ge\max(2,\lceil\log_2(8J/\delta)\rceil)$ to obtain a lower proportion of at least $\delta/2$. The frozen whole-row carry phases and the prescribed endpoint congruence continue to hold along this same progression. The only possible unpaid primes now lie in

$$
 T^{1/H}<p\ll T^{g-1+\epsilon}.
$$

Their total number counted with multiplicity is at most $LDH+O(1/\log T)$, since $W\ll T^{LD}$. One may also assume every residual $p\le T$ occurs **only once**, at a further cost $o(T)$: the root-lifting count for repetitions is $\ll_{N,L} T\sum_{p>T^{1/H}}p^{-2}+\pi(T)=o(T)$. An unpaid prime in this part of the annulus therefore needs only one additional higher-level carry, whereas larger primes may still have higher powers. In endpoint variables $N\asymp T^D$, the powers at the two ends are $1/(DH)$ and $(g-1+\epsilon)/D$, up to constant factors in the cutoffs. For the quadratic or higher top row these exponents still leave a genuine interval. Taking the smoothness exponent $u$ arbitrarily large in the independent public theorem changes its degree $R$ and its cutoff $K$; that quantifier cannot be exchanged with the choice of pencil. Positive lower natural density of adjacent self-dividing integers in the ambient integers does not supply their count on the zero-density polynomial endpoints. There is consequently still no unconditional complete width-19 witness from this comparison. [Adjacent-density result and scope](https://github.com/kaleidoKurt/open-math-agents/blob/d8ff82f394bac76c8a2b854f050fabbf3fee67f4/research/erdos396/consecutive-divisibility/Consecutive.md)
