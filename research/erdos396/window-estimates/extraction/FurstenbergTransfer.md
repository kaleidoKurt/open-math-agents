# Arithmetic progression structure of descending witnesses

Write $C(n)=\binom{2n}{n}$, $D_K(n)=\prod_{j=0}^{K-1}(n-j)$ and $\mathcal D_K=\{n\ge K:D_K(n)\mid C(n)\}$. The $K\ge1$ families decrease with $K$. A width-$L$ square is $W_L(a)^2\mid C(a)$, $W_L(a)=\prod_{i=1}^L(a+i)$.

**Dichotomy.** If the infinitude assertion of Erdős #727 fails at any fixed width, there is a single integer $K_0$ such that for every $\epsilon>0$,
$$
 \sup_{b\ge0,\ d\ge1}\#\{0\le z<X:b+dz\in\mathcal D_{K_0}\}
   \ll_{\epsilon,K_0,\text{fixed cover}} X^\epsilon \qquad(X\ge2).
\tag{1}
$$
Only nonnegative integer starts and positive integer common differences are needed. Thus positive upper counting dimension along arithmetic progressions at every cofinally large fixed width implies #727. Conversely #727 gives intervals of arbitrarily many consecutive members of every $\mathcal D_K$, arbitrarily far out. In particular the following three conditions are equivalent:

1. At each square width #727 has infinitely many starts.
2. At each fixed descending width the set of endpoints contains arbitrarily long intervals.
3. At cofinally large fixed descending widths the set of endpoints contains arbitrarily long nonconstant arithmetic progressions, with arbitrary common differences.

The equivalence also has an elementary proof, after the singular-prime compactness input below. The subpower estimate (1) uses the modern Furstenberg theorem. The proof does not establish that bare #396 supplies an arithmetic progression at any prescribed fixed width.

## From a limit of witnesses to a finite cover of an entire tail

For every converging endpoint type of unbounded successful widths, failure of #727 forces a set $E_0$ of odd primes with $\sum_{p\in E_0}1/p=\infty$. Each $p$ admits a fixed $h_p=j_p+1\ge1$, such that $n_s-h_p\to-1/2$ in $\mathbb Z_p$ and $v_p C(n_s-h_p)=0$ eventually on the sequence defining the type. [Height-transfer input](https://github.com/kaleidoKurt/open-math-agents/blob/33e4391eb30e09d6f036ea936afb6a8334f70889/research/erdos396/window-estimates/height/HeightTransfer.md) · [Fixed-shift identity](https://github.com/kaleidoKurt/open-math-agents/blob/33e4391eb30e09d6f036ea936afb6a8334f70889/research/erdos396/window-estimates/height/SubwindowExtraction.md)

For explicit compactness, record $n\in\widehat{\mathbb Z}$ and every coordinate $v_pC(n-h)$ in $\mathbb N_0\cup\{\infty\}$, the one-point compactification of the discrete nonnegative integers, for all primes $p$ and all $h\ge1$. Put the coordinate equal to $\infty$ for $n<h$. The resulting countable product of compact metric spaces $Z$ is compact metric. Write $x(n)$ for the recorded point and
$$
 \mathcal T=\bigcap_K\overline{\{x(n):n\in\mathcal D_K\}}\subset Z .
$$
Every $\theta\in\mathcal T$ is the limit of $x(n_s)$ with $n_s\in\mathcal D_s$, by choosing distance $<1/s$. The convergent coordinates in the compactification persist under all further subsequences. Thus the supplied $E_0$ and $h_p$ are valid for $\theta$. If $\mathcal T$ is empty, some $\mathcal D_K$ is empty and the dichotomy follows directly.

For any prescribed $B>1$, choose finite $S\subset E_0$ with
$$
 \Delta(S):=\sum_{p\in S}\frac{\log(2p/(p+1))}{\log p}>B .
$$
This is possible since the summands dominate $1/p$ for all sufficiently large primes. The simultaneous cylinder $\{v_p C(n-h_p)=0:p\in S\}$ denotes an open set of recorded states, since the coordinate $\{0\}$ is clopen. These cylinders cover $\mathcal T$. By compactness finitely many suffice. Their open union already contains the closure of all $x(\mathcal D_{K_0})$ at one fixed $K_0$, since otherwise the decreasing closed complements inside those closures have a common point of $\mathcal T$. Increase $K_0$ beyond the finitely many shifts so all $n-h_p$ appearing here are nonnegative. The cover, its primes, its shifts and $K_0$ are fixed independently of $\epsilon$. The primes and shifts may differ between the finitely many cylinders.

## Counting on an arbitrary progression

For each fixed $p$ let $A_p\subset[0,1]$ be the compact digit set having only $0,\ldots,(p-1)/2$ in at least one base-$p$ expansion. It is forward invariant for multiplication by $p\bmod1$ and has dimension $1-\delta_p=\log((p+1)/2)/\log p$. Zero is an allowed digit, so the finite expansion followed by zeros of any permitted integer can be used. Corso and Shmerkin prove a covering bound for arbitrary affine copies of any fixed finite family of these sets. Their Corollary 1.17 assumes only pairwise multiplicative independence, which distinct primes satisfy. For slopes bounded by $K$ the covering number at scale $r$ of the intersection is $O_{S,K,\epsilon}(r^{-\max(1-\Delta(S),0)-\epsilon})$, uniformly in the translates. [Corso–Shmerkin, §§1.6 and 6.2](https://arxiv.org/html/2409.04608#S1.SS6)

For $n=b+dz$, $0\le z<X$, let $k_p=\lceil\log_p(dX)\rceil$. On these indices, the integer $\lfloor(n-h_p)/p^{k_p}\rfloor$ changes at most once for each $p$. Partition the indices into at most $|S|+1$ runs with all these quotients fixed. If a point meets the cylinder, the bottom $k_p$ digits of $n-h_p$ are permitted by Kummer. On each run this puts $z/X$ in some affine image of $A_p$ with slope $p^{k_p}/(dX)\in[1,p]$. Thus the normalized accepted indices lie in a Corso–Shmerkin intersection and are $1/X$-separated. The covering theorem at $1/(2X)$ proves the exponent $\max(1-\Delta(S),0)+\epsilon$ on each run, uniformly in $b,d$, indeed uniformly also in all integral $h_p$ when restricting to $n-h_p\ge0$. Summing the finite cover with $\Delta(S)>1$ gives (1).

For the elementary alternative, a single set $p\nmid C(n-h)$, $n\ge h$, cannot contain a nonconstant $p$-term progression. Write the positive common difference as $p^v d_0$, $p\nmid d_0$. Along its $p$ consecutive indices the digit in position $v$ runs through all residues modulo $p$. Select one such prime in each of the finitely many cylinders and color covered endpoints by one containing cylinder. Write $r$ for the number of colors and $P$ for the largest selected prime. The finite van der Waerden theorem applied to progression indices excludes a progression of length $W(r,P)$ in $\mathcal D_{K_0}$. Conversely, if $W_L(a)^2\mid C(a)$, then for all $K\le t\le L$ we have $D_K(a+t)\mid W_t(a)$, $W_t(a)^2\mid C(a)$, and
$$
 W_t(a)C(a+t)=2^t C(a)\prod_{j=1}^t(2a+2j-1).
$$
Thus all $a+K,\ldots,a+L$ lie in $\mathcal D_K$. Taking arbitrarily large $L$ and its arbitrarily large successful starts proves 1 ⇒ 2. The implication 2 ⇒ 3 is immediate, and the finite-cover argument proves 3 ⇒ 1.

## What independence gives and what it cannot supply

Burrell and Yu work with rational independence of $1/\log p_1,\ldots,1/\log p_k$. Equivalently the vector of ratios to the other logarithms, anchored at $p_1$, together with 1 is rationally independent. Unique factorization proves rational independence of the logarithms themselves. Baker's linear-logarithm theorem does not transfer this to their reciprocals. The six exponentials theorem does imply a strong triple among a sufficiently large collection: for two fixed primes $p,q$, put $\tau=\log p/\log q$. A dependent third reciprocal $1/\log r$ has $\tau\log r\in\mathbb Q\log p+\mathbb Q\log r$, so $r^\tau$ is algebraic. Also $q^\tau=p$. If two further distinct primes $r,s$ were both exceptional, the six exponentials for $(\log q,\log r,\log s)$ and $(1,\tau)$ would all be algebraic, which is impossible. Thus at most one other prime is exceptional for a fixed pair. This triple argument does not yield a large reciprocal-independent tuple from a dense prime band; even an arbitrarily large rational projective plane configuration with no three collinear can have rank three. The pairwise hypothesis in the newer Corso–Shmerkin bound permits use of the entire band immediately. [Burrell–Yu, §§3, 6.3 and 6.4](https://arxiv.org/html/1905.00832#S3) · [Corso–Shmerkin, Corollary 1.17](https://arxiv.org/html/2409.04608#S1.SS6)

Burrell and Yu's stronger finite-set claim in the subcritical dimension regime is a conjecture. Corso–Shmerkin gives the upper covering exponent zero, which yields integer counts $O_\epsilon(X^\epsilon)$ and does not prove finiteness. An additional unconditional obstruction for the occupied multiplicative scales is proved in [FurstenbergScales.md](FurstenbergScales.md). [Yu, Conjecture 1.4 and Remark 1.5](https://arxiv.org/html/2004.05924#S1)

Quantitatively, for $S\subset[Y,2Y]$, $\delta_p<\log 2/\log Y$. Exceeding $\Delta(S)=1$ therefore requires more than $\log Y/\log 2$ primes. The fixed-pair triple argument alone is insufficient for this threshold. A positive proportion of the dyadic prime band is more than enough for Corso–Shmerkin.

## An infinite finite-sums set forced by half-integer anchors

For every fixed finite $S\subset E_0$, one may find infinitely many positive differences $d_i$ of the endpoints such that every sum of distinct $d_i$ belongs to the exact unshifted avoidance set $p\nmid C(m)$ for all $p\in S$. For each $p$, write $x_{p,s}=n_s-h_p$. All sufficiently late $x_{p,s}$ have permitted digits and converge to $-1/2$ in $\mathbb Z_p$, whose digits are all $(p-1)/2$. After all previous differences have been chosen, pick for each $p$ an exponent $e_p$ exceeding the digit positions of the previous sum. Take $r$ so late that $x_{p,r}$ is permitted and congruent to $-1/2\bmod p^{e_p}$ for all $p$. Take $s>r$ still later, with $n_s>n_r$, with permitted $x_{p,s}$, and with the initial all-half block of $x_{p,s}$ extending beyond all digits of $x_{p,r}$, for each $p$. The difference $d_i=x_{p,s}-x_{p,r}=n_s-n_r$ has permitted digits by subtraction without a borrow and vanishes modulo $p^{e_p}$. This new digit block is disjoint from all previous ones in every base, which proves the assertion for every finite sum. Enumerating $E_0$ and increasing the list of primes at successive stages gives a single sequence of differences whose finite sums from a sufficiently late tail pass at every specified finite subset of $E_0$.

For scale, the abstract infinite set of finite sums of $2^{2^j}$, $j\ge0$, already meets **every** $X$-term arithmetic progression in $O(\log(2X))$ points. If $v=v_2(d)$ and $H=\lceil\log_2 X\rceil$, the $X$ progression terms give distinct residues after dropping the fixed lowest $v$ bits and retaining the next $H$. Only the $O(\log(2H))$ powers of two in the interval of positions $[v,v+H)$ are available, in fact at most $1+\lfloor\log_2(H+1)\rfloor$. Thus at most $O(H)$ patterns occur. This example demonstrates compatibility of an infinite disjoint-block finite-sums structure with progression-uniform subpower estimates. It makes no claim about its digits in the witness-selected odd bases.

The same example meets base-two exponential shells only at exponents $k=2^j$, with possible neighbors when the two closed intervals share an endpoint. The lower generators sum to less than the largest generator, so every nonempty finite sum stays within its largest generator's shell. These occupied exponents have upper Banach density zero. Positive upper Banach density of occupied exponential scales at every cofinal descending width would imply #727 by contraposition. Here no converse is claimed for that sufficient condition.
