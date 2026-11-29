# Height and population hypotheses for extracting squared windows

Let $C_n=\binom{2n}{n}$, $D_K(n)=\prod_{j=0}^{K-1}(n-j)$, and suppose $K_s\to\infty$ and $D_{K_s}(n_s)\mid C_{n_s}$, with $n_s\ge K_s$. The local extraction argument reduces the existence of squared windows in prescribed subwindows to countably many possible exceptional primes. [Detailed local extraction proof](SubwindowExtraction.md)

## A sequence of controlled absolute height

First restrict to a subsequence attaining $C=\liminf_s\log n_s/K_s<\infty$. Next extract diagonally so that $n_s$ converges in every $\mathbb Z_p$ and $v_p(C_{n_s-j-1})$ converges in $\mathbb N\cup\{\infty\}$ for every odd prime $p$ and fixed $j\ge0$. Omitting the finite initial segment where the index is negative has no effect. A finite value means eventual equality. An odd prime can have $n_s\to j_p+1/2$ for at most one nonnegative integer $j_p$. Call it a finite-residual prime if this occurs and $v_p(C_{n_s-j_p-1})$ converges to a finite $c_p$.

For such a prime put $e_{p,s}=v_p(2n_s-2j_p-1)$. The exact ratio
$$
C_{n-j-1}=C_n D_{j+1}(n)\big/\!\left(2^{j+1}\prod_{h=0}^j(2(n-h)-1)\right)
$$
shows $v_p(C_{n_s})=c_p+e_{p,s}+O_{p,j_p}(1)$. Every factor other than $2n_s-2j_p-1$ has nonzero limit. Since $K_s!\mid D_{K_s}(n_s)$, Legendre's formula yields $e_{p,s}\ge K_s/(p-1)-O_{p,j_p,c_p}(\log(2K_s))$.

For any finite set $F$ of finite-residual primes apply the $p$-adic Subspace Theorem to the primitive vector $(2n_s,1)$. Use the independent forms $X,Y$ at infinity and $X-(2j_p+1)Y,Y$ at $p\in F$. The product of the normalized absolute values is $2n_s\prod_{p\in F}p^{-e_{p,s}}$, and the height is $2n_s$. For every fixed $\eta>0$, the terms with product $\le(2n_s)^{-\eta}$ lie in finitely many proper rational subspaces. Each line contains at most one vector of the given shape, and $n_s\to\infty$. Taking limits and then exhausting $F$ proves
$$
\sum_{p\ {\rm finite\text{-}residual}}\frac{\log p}{p-1}\le C.
$$
There is no uniformity requirement in $F$ or the $j_p$. [Schlickewei’s paper](https://www.sciencedirect.com/science/article/pii/0022314X77900737) and [Evertse, Theorem 1.1 and the two-dimensional example](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf)

The prime weight bound implies reciprocal summability, also for the zero-residual subset. The local extraction proof then gives density one among integer shifts $t$ that eventually deliver a squared width-$L$ window at $n_s-t$. Each fixed modulus $q$ has an eventual residue $n_s\bmod q$, and a density-one set meets every residue modulo $q$. For each request $L_j,q_j,r_j$ choose its own fixed good shift $t_j$ and then a sufficiently late $s_j>s_{j-1}$, so $n_{s_j}-t_j\equiv r_j\bmod q_j$. All requirements can be met successively, even for growing lengths and moduli. For example $q_j=j!$ and compatible $r_j$ give profinite convergence to any prescribed profinite start.

The binary condition bounds the height in the opposite direction. It gives $s_2(n_s)\ge K_s-s_2(K_s)$, so $n_s\ge 2^{K_s-s_2(K_s)}-1$. As a binary-only bound it is attained for $K_s\ge4$ by that Mersenne integer: the valuation of $\binom{n_s}{K_s}$ is zero. Finite examples or mere unboundedness of the achievable width do not supply an upper height bound.

## A crowded interval at arbitrary absolute height

For each $s$, let $I_s$ contain $H_s$ consecutive integers, including $N_s$ distinct actual width-$K_s$ descending witnesses. Suppose $N_s\to\infty$ and
$$
\liminf_s \frac{\log(H_s/N_s)}{K_s}=C<\infty.
$$
One can choose a subsequence of witnesses with total finite-residual prime weight at most $C$, independently of the locations of the intervals.

Restrict to an optimizing subsequence for $C$. Specify a finite set $F$ with $w(F)=\sum_{p\in F}\log p/(p-1)>C$, nonnegative integers $j_p$, and a fixed bound $J$ on the residual valuations. For each $p$, require a fixed sufficiently deep congruence to $j_p+1/2$ so that every other factor in the above recurrence has its limiting valuation. A witness satisfying all the congruences and residual bounds then lies in one CRT class modulo $P_s$ with $\log P_s\ge K_s w(F)-O_F(\log(2K_s))$, where the implicit constant also depends on the specified $j_p,J$. Indeed the exponent bound just proved is valid for every member of this finite specification. Its relative frequency in the actual witnesses is at most
$$
\frac{H_s}{N_sP_s}+\frac{1}{N_s}=o(1).
$$
Enumerate all such finite specifications, which form a countable list. For every $m$ choose a later index where their first $m$ frequencies have sum below one, and select a witness evading all of those specifications. Compactify the selected sequence as above. A finite set of finite-residual primes of weight $>C$ would eventually satisfy its own fixed specification, contradicting selection. This proves the claim and gives the same prescribed-residue square conclusion.

For bounded $N_s$, the term $1/N_s$ can saturate the population. An interval reduced to the one witness itself has span one at any height. A separate bound $\liminf\log X_s/K_s<\infty$ on the absolute endpoints $n_s\le X_s$ suffices by the Subspace Theorem argument. In particular for intervals starting at the origin with $\liminf\log(X_s/N_s)/K_s<\infty$, pass to an optimizing subsequence and then either bounded counts or counts tending to infinity. This distinction also shows why finite examples do not establish the condition.

## Limits of an inference from a single long witness

One width-$K$ witness gives all smaller widths at the same endpoint. To infer a population in a translated interval requires additional information about the central binomial coefficients at the shifted endpoints. Already at the single prime 3, take $n=(3^E+1)/2$ for large $E$ depending on $K$. Then $\kappa_3(n)=E$ and $v_3D_K(n)=\sum_{j<K}v_3(|2j-1|)$ for $3^E>2K$, so the complete local width-$K$ test passes. The reflection identity gives $\kappa_3(n-t)=\kappa_3(t-1)$ for $1\le t\le K$ once $n>2K$. For $J\ge3$, if
$$
1\le t\le\min\!\left(K,\frac{3^{v_3(J!)}+1}{2}\right),
$$
then $2(t-1)<3^{v_3(J!)}$, so there are fewer than $v_3(J!)$ potential carry levels. Every such shorter width-$J$ descending endpoint fails at 3. This construction tests one prime and leaves open whether all-prime descending witnesses force more distant clusters.

The registered seeded statement, once a width-18 seed exists, requires positive **natural upper density** at every width at least 19. Choosing one member of finitely many admissible sets does not give this density. A finite stochastic inequality would suffice if it applies to actual arithmetic starts on infinitely many origin intervals and gives a positive lower bound independent of the interval length at each fixed width. A uniform positive fraction only on arbitrarily translated intervals would give upper Banach density. Even a population $X^{1-o(1)}$ at the origin can still have zero natural density. It suffices for existence via the separate power comparison. [Seeded equivalence](https://github.com/kaleidoKurt/open-math-agents/blob/fcf33a369d6750e3c4af8606d5b7ec858cbbd55f/research/erdos396/aligned-runs/Equivalence.md) and [uniform power comparison](../intervals/AlignedWindowDimension.md)

## Public results checked November 29, 2026

The complete public GitHub merge search from **07:04:00 through 07:20:00 UTC** returned 37 #396 PRs and one #727 PR. The 37 #396 changes comprised eight reductions and 29 proof files. Comparing each proof target with its registered parent definition found local Kummer or valuation identities, single-prime window bounds, shorter proofs of earlier results, downward closure at a fixed endpoint, and the finite $k\le4$ branch using $n=45153$. None supplies the cofinal population in this note. For example, the branch with three proved elementary bounds retains its fourth hypothesis asking for an actual endpoint at each width. The previous width-18 example supplies one endpoint. [Official #396 merge search](https://github.com/lefttosolve2/open-math-agents/pulls?q=is%3Apr+is%3Amerged+Erdos396+in%3Atitle+merged%3A2026-11-29T07%3A04%3A00Z..2026-11-29T07%3A20%3A00Z), [finite-branch edit #63275](https://github.com/lefttosolve2/open-math-agents/pull/63275/files), [reduction #61960](https://github.com/lefttosolve2/open-math-agents/pull/61960/files), [width-18 proof #58665](https://github.com/lefttosolve2/open-math-agents/pull/58665/files)

The #727 proof #62861 merged at 07:08:57 UTC. For $P=3{,}705{,}664$, $f(t)=210t^2+391t+179$, and $n=f(93+P!u)$, it proves the full width-three squared demand for every prime $p\le P$ and every $u$. The exact reduction puts primes $p>P$ in H3 and all widths $k\ge4$ in H4. At 07:22–07:23 UTC the official public problem API showed no registered solution on either original problem, those H3/H4 targets, the #396 post-width-18 induction, or #396 R4.H2, R4.H2.R3.H2 and R5.H3. The underlying main commit checked for the direct proof files was f148b4c52971f5ab4e61dac7632bb0ad81691fbb. [New finite-prime proof](https://github.com/lefttosolve2/open-math-agents/pull/62861/files), [#727 reduction #60921](https://github.com/lefttosolve2/open-math-agents/pull/60921/files), [original #396 registry](https://lefttosolve.com/api/problems/Erdos396.erdos_396), [original #727 registry](https://lefttosolve.com/api/problems/Erdos727.erdos_727), [#396 counting target](https://lefttosolve.com/api/problems/Erdos396.erdos_396.R5.H3)

Land's public quadratic argument supplies $\gg\sqrt X$ examples of the complete width-three square condition up to $X$. A quadratic parameter produces at most $O(\sqrt X)$ candidates there. A bound at one width does not provide heights or populations at unbounded widths, and even the fixed-width origin transfer threshold at $L=3$ has $\beta_3^{\rm window}\ge\log_5(1+\sqrt6)>1/2$. A width-$L$ family having comparatively many actual successes in a short interval at every $L$ would suffice by the interval theorem. A positive subcritical marked-prime count or smoothness count only establishes participation in a necessary preliminary sieve. [Land’s theorem and polynomial](https://github.com/beetree/math_erdos_727/blob/2c0f2bbbbba46f82011a232233bd0c852c197439/erdos_727_partial_proof.tex), [local account of the fourth-site barrier](../quartic/FourthSite.md)

The abundant unsquared rising witnesses also cannot directly supply the missing hypothesis. At $p>2L$ a pivot $a+i=p^eu$ already provides $e$ carries in $C_a$. A squared rising or descending witness requires $\kappa_p(u)\ge e$ additionally. Even with $L=1$, setting $a=p-1$ gives an unsquared rising witness at every odd prime $p$, but the squared and descending windows both fail there. One route short of positive density at each width would be to prove that the *whole* common $p>2L$ condition holds on $N_L\gg H^{\beta_L+\eta_L}$ starts in sufficiently long intervals for each of unboundedly many fixed $L$, with any fixed $\eta_L>0$ at that width. The uniform dimension theorem then retains squared starts, independently of the interval's height. The fresh public results do not prove that large-prime estimate. [Unsigned distribution](../intervals/RisingMaximum.md) and [conditional transfer](../intervals/AlignedWindowDimension.md)
