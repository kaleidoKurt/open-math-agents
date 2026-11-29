# Arbitrarily long ordinary gaps in central-binomial self-divisibility

Let $G=\{m\ge1:m\mid C(m)\}$ with $C(m)=\binom{2m}{m}$. For every fixed set of distinct integer offsets $h_1,\dots,h_k$, $k\ge1$, the lower natural density of starts $n$ such that **every** $n+h_i$ lies outside $G$ is at least

$$\left[\frac{2^{1-k}\log(1+1/k)}{k}\right]^k.$$

The same constant bounds the lower relative density in each fixed residue class of starts. Finite initial values for which a site is nonpositive have no effect. In particular $G$ has unbounded gaps. Every ordinary width-$L$ descending endpoint belongs to $G$ at its top site, so every fixed width $L\ge1$ has arbitrarily long intervals without an endpoint. This statement is consistent with existence of a width-$L$ witness elsewhere.

## Counting failure certificates

Choose $1/(k+1)<\alpha<\beta<1/k$. Count ordered tuples of primes $X^\alpha<p_i\le X^\beta$ with $p_i\mid n+h_i$ for $1\le n\le X$. For each tuple require

$$\{(n+h_i)/p_i^j\}<1/2\qquad(1\le i\le k,\ 2\le j\le k).$$

The level $j=1$ vanishes by divisibility. At higher levels $j\ge k+1$, $p_i^j>2(X+\max_i|h_i|)$ for large $X$, by the strict lower margin in $\alpha$. Thus Kummer gives $v_{p_i}C(n+h_i)=0$ exactly. No upper bound on $v_{p_i}(n+h_i)$ is needed. Tuple primes are distinct automatically once $X^\alpha>\max_{i\ne l}|h_i-h_l|$. For $k=1$ there are no higher coordinates and this distinctness restriction is empty.

The subcritical mixed-shift torus estimate gives the limiting normalized incidence $[2^{1-k}\log(\beta/\alpha)]^k$: the half-box has volume $2^{-k(k-1)}$, and the prime harmonic mass of each band is $\log(\beta/\alpha)+o(1)$. Each site has at most $k$ primes in the band because the product of $k+1$ such primes would exceed $X+\max_i|h_i|$. Thus each start supports at most $k^k$ ordered tuples. Divide by this bound, take $X\to\infty$ for each fixed compact band, and then expand the band to its open endpoints. In particular no uniform error in moving exponent ranges or in $k$ is required. [Mixed-shift proof](https://github.com/kaleidoKurt/open-math-agents/blob/33e4391eb30e09d6f036ea936afb6a8334f70889/research/erdos396/window-estimates/moments/WindowMoments.md)

## Independent check of the exponential-sum step

Include an optional fixed congruence $n\equiv r\pmod D$ with $D\ge1$; the unrestricted case has $D=1$. The congruences select one start modulo $D\prod_i p_i$ for large $X$. The zero Fourier mode gives $X/(D\prod_i p_i)+O(1)$ per tuple. Since $k\beta<1$, all the $O(1)$ errors together are $o(X)$. For distinct-prime sums the omitted diagonals have vanishing harmonic mass. Normalizing by $X/D$ gives the same leading constant.

For any fixed nonzero Fourier mode, freeze all tuple primes except one active prime $q\asymp Q$. Write $P_0=\prod_{p_i\ne q}p_i$. The inner sum on the CRT progression $n=n_0+DqP_0t$ is geometric, with increment

$$F(q)=Aq+DP_0\sum_{j=1}^{k-1}b_j/q^j,$$

where $A$ is constant as $q$ varies and $b_j$ are the Fourier coefficients at this marked prime. All dependence on the offsets and the moving CRT representative $n_0$ in the initial phase disappears on taking absolute values. Taking another derivative of $n_0(q)$ would be unjustified; the argument never does so. In a dyadic box the progression length is $O(T)$, $T=X/(DP_0Q)$. With $s=\min\{j:b_j\ne0\}$, $C_0=DP_0/Q^s$, one has $Q,T,TC_0\gg X^\delta$ for some fixed $\delta>0$. Indeed $TC_0=X/Q^{s+1}$ and $(s+1)\beta\le k\beta<1$.

Take $0<\epsilon<\delta/4$ and $U=\lfloor TX^{-\epsilon}\rfloor$. When $\|F(q)\|>1/(4U)$ the progression costs $O(U)$. Otherwise $|\sum_{t=1}^U e(tF(q))|\gg U$ by the geometric formula. Therefore the exceptional fraction among *all integers* in $(Q,2Q]$ is bounded by a constant times the normalized second moment of the short sum. On expansion, the diagonal and differences $v\le U X^{-\epsilon}$ contribute $O(U^{-1}+X^{-\epsilon})$. For the others, $X^{\delta-2\epsilon}\ll v C_0\ll X$. For any sufficiently large fixed derivative order $d\ge3$ the $d$th derivative of $vF$ is of one sign with magnitude comparable to $vC_0/Q^d$ on $(Q,2Q]$. The first inverse-power term dominates the later terms uniformly, since the mode is fixed and $Q\to\infty$. Reflection of the phase handles a negative derivative. Choose $d$ with $Q^d\gg X^{1+\delta'}$. The three factors in the normalized derivative test are bounded by positive powers of $Q^{-1}$, $vC_0/Q^d$, and $(vC_0)^{-1}$. All save a fixed power of $X$. Each dyadic box thus contributes $O(X^{1-c})$ to the absolute nonzero mode sum, and the $O((\log X)^k)$ boxes preserve the saving. A truncated edge box can be enlarged to the adjacent full dyadic box in the nonnegative resonance bound. Weyl approximation then gives the half-box volume; its boundary has measure zero. [Arias de Reyna, derivative estimate, equation (1)](https://arxiv.org/html/2407.02094v1)

For up to three shifts there is a shorter elementary proof of positivity. A number with a prime factor $p>\sqrt{2X}$ cannot lie in $G$ when it is at most $X$. Summing over $p$ counts a limiting fraction $\log 2$, also in a fixed progression by CRT. A union bound over potential successes gives $1-k(1-\log 2)>0$ for $k\le3$. Pomerance recorded this single-site obstruction and also the positive semiprime ratio example $3p/2<q<2p$. The primary work we located treats one-site divisibility and its powers. The arbitrary fixed-shift conclusion here uses the mixed-shift estimate. [Pomerance’s original question](https://westcoastnumbertheory.org/wp-content/uploads/2019/12/wcnt-problems-2018.pdf) · [Sanna](https://iris.unito.it/bitstream/2318/1651940/1/centrbinomdiv.pdf) · [Ford and Konyagin](https://www.ford126.web.illinois.edu/wwwpapers/binomial.pdf)

## Consequence for normalized extraction

Fix any source length $K$ and any target width $L\ge1$. Take an arbitrarily large interval $S=[a+1,a+K]$ of $K$ integers outside $G$ supplied by the theorem; insist on $a\ge L$. There is a set of positive integral steps $d$ of positive lower density for which the entire spaced product $\prod_{s\in S}ds$ divides $C(ds')$ for every $s'\in S$. The elementary semiprime dilation proof suffices if only pointwise self-divisibility on the source AP is desired. Every normalized endpoint in $S$ fails even its own top factor, so none can supply the ordinary width-$L$ product. This now rules out **every finite uniform source length** for a deduction locating the target within the normalized template, including $L=19$. An extraction constructing an endpoint elsewhere or using information about selected steps beyond these divisibilities is outside this obstruction. [Dilation theorem and concrete arithmetic](Dilation.md)


## One success among prescribed failures

There is also a positive lower density of \(n\) that divide their own central binomial coefficients while \(n+j\) fails at every shift in any prescribed finite set of nonzero integers. This holds in every fixed progression and permits arbitrary fixed central powers. With all divisors on the same multiplicative ray, every finite vector of exact exponents occurs with positive natural density. The first result distinguishes an isolated genuine success from a gap containing only failures. [Isolated-center theorem](IsolatedCenters.md) · [Exact powers at fixed dilations](DilationPatterns.md) · [Lean scaling counterexample](../lean/Dilation.lean)
