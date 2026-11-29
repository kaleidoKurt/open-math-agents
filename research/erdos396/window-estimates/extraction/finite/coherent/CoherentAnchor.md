# The common half-integer anchor

Write $C(b)=\binom{2b}{b}$, $H(b)=[2b+1\mid C(b)]$, and $\kappa_p(b)=v_p C(b)$. Include $H(0)=1$. The positive indices are [OEIS A073076](https://oeis.org/A073076).

## Exact worst-case criterion

For a coherent anchor $h+1/2$, the test for the shift $t=h+1+b$ at a singular odd prime is $v_p(2b+1)\le c_p+\kappa_p(b)$. The following are equivalent for a given length $L$.

1. Every abstract assignment $c_p\in\mathbb N\cup\{\infty\}$ to all odd primes admits $L$ consecutive good shifts beyond the anchor.
2. There are $L$ consecutive indices with $H(b)=1$.
3. There are $L$ consecutive **odd** integers $m$, at spacing two, with $m^2\mid\binom{m}{(m-1)/2}$.

For the equivalence of the first two statements take the all-zero assignment in one direction and use monotonicity in the other. For the third use $m=2b+1$, $\binom{2b+1}{b}=mC(b)/(b+1)$ and $\gcd(m,b+1)=1$. Equivalently $m$ divides the $b$-th Catalan number. The middle-row square criterion also appears as the odd subsequence of [OEIS A080394](https://oeis.org/A080394). Cofinal block lengths are unaffected by whether zero is included.

For actual endpoints $n_s$ with cofinal descending widths, the earlier finite-shift transfer gives the eventual arithmetic conclusions at any fixed good block, for all primes governed by the common-anchor tests. If a fixed finite prime set is excepted, arbitrary block lengths give arbitrarily long runs away from that set, to which the finite-prime restoration theorem applies. A single listed length gives the corresponding finite conditional statement when all odd primes have the common anchor. Realizability of every abstract assignment is an extra hypothesis. [Fixed-shift recurrence](https://github.com/kaleidoKurt/open-math-agents/blob/33e4391eb30e09d6f036ea936afb6a8334f70889/research/erdos396/window-estimates/height/SubwindowExtraction.md) · [Finite-prime restoration](../../lean/Aligned727.lean)

Indeed the actual all-zero assignment would already give a positive answer to the Graham–Erdős 105 problem. For $x_s=n_s-h-1\to\infty$, eventual equality $c_p=0$ for $p=3,5,7$ forces $\gcd(C(x_s),105)=1$ eventually. The common anchor adds the independent simultaneous conditions $x_s\to-1/2$ at those primes. The same observation applies to every specified finite subset of zero-residual primes. The two-base theorem and the status of the three-base problem distinguish the two quantifiers. [Erdős, Graham, Ruzsa and Straus](https://fanchung.ucsd.edu/ron/papers/75_03_prime_factors.pdf) · [Graham’s problem](https://www.erdosproblems.com/376)

## Exact test and finite evidence

For an odd prime power $p^e\parallel m=2b+1$, put $u=m/p^e$. Then

$$
 \kappa_p(b)=\kappa_p((u-1)/2)
 =\sum_{j\ge1} [\lfloor u/p^j\rfloor\text{ is odd}].
$$

The low $e$ digits of $b$ equal $(p-1)/2$ and generate no carry. At a higher level set $q=p^j$, $u=Aq+r$, $1\le r<q$. If $A$ is even then the residue of $(u-1)/2$ modulo $q$ is $(r-1)/2<q/2$. If $A$ is odd the residue is $(q+r-1)/2\ge q/2$, since $r$ is positive and even. In particular zero carries are equivalent to every non-unit digit of $u$ being even. If there are at least $e$ carries, at least one contributing level satisfies $j\ge e$, forcing $u>p^e$. Every exact prime power of $m>1$ is therefore strictly smaller than $\sqrt m$, and $m$ has at least three distinct prime factors.

The independent segmented factorization in `anchor_runs.cpp` checked all $1\le b\le30,000,000$. There are 2,423,513 hits. The first starts of lengths one through six are respectively **97, 1,291, 20,168, 200,570, 479,394, 22,893,174**. The maximum length in this interval is six. An extended exhaustive scan through 1,000,000,000 finds 88,564,739 hits. The first starts of lengths seven, eight and nine are 39,740,274, 261,871,113 and 722,507,631. The maximum over this larger interval is nine. The independent program `check.py` uses the factorial form of Legendre's formula to certify each displayed block and both adjacent failures. It also compares against actual binomial coefficients through 2,000.

## Finite-prime obstruction to ordinary-to-half descent

Fix an odd prime $p$, an ordinary descending width $D$, a finite set $S$ of primes containing $p$, and surplus $J\ge0$. Infinitely many odd $m$ satisfy

$$
 v_q C(m)\ \ge\ J+ v_q(m(m-1)\cdots(m-D+1))\quad(q\in S),
 \qquad p\mid m,\quad \kappa_p((m-1)/2)=0 .
$$

Choose $p^e>D$ and $k>J+e+v_p((D-1)!)+1$. Set

$$
 m=p^e(p^k-2+2p^k w).
$$

Take $w$ with sparse digits zero or one in base $p$. The positive odd cofactor has all non-unit digits even. The base-$p$ digits of the cofactor at positions 1 through $k-1$ equal $p-1$, yielding at least $k-1$ ordinary carries. The $p$-demand is exactly $e+v_p((D-1)!)$.

For each $q\ne p$ in $S$ choose $f_q>J+v_q(D!)$ with $q^{f_q}>D$, and impose $m\equiv-1\bmod U$, $U=\prod_{q\in S\setminus\{p\}}q^{f_q}$. The linear congruence for $w$ is solvable since the coefficient is $2p^{e+k}$, coprime to the odd part of $U$, and the parity condition holds automatically. Modulo $U/\gcd(U,2)$ represent the required class by a nonnegative integer $N$. Choose $w$ as a sum of $N$ distinct powers of $p$ at positive exponents divisible by the order of $p$ modulo this modulus. Use order one for modulus one, and add suitable multiples of the modulus to $N$ to obtain arbitrarily large choices. Now $v_q(D_D(m))=v_q(D!)$, and all $f_q$ terminal digits of $m$ are $q-1$. This proves the claim. It rules out a pointwise transfer based on any finite number of ordinary local tests. Full descending divisibility at all primes for these $m$ is a separate requirement.

## A constructive supply of prime-power-smooth candidate blocks

Given $L\ge1$ and $0<\epsilon<1/2$, there exist a constant $c_{L,\epsilon}>0$ and infinitely many $b$ with the following properties at every $u=b,\dots,b+L-1$.

- Every exact prime power $p^e\parallel 2u+1$ is at most $(2u+1)^\epsilon$.
- Every test $v_p(2u+1)\le\kappa_p(u)$ for $p\le c_{L,\epsilon}\log b$ succeeds.

Here is an elementary version of the Balog–Wooley polynomial construction with these extra conditions. For $i=1,\ldots,L$ put $a_i=2i-1$. Pick pairwise coprime squarefree integers $g_i$ with $\varphi(g_i)/g_i<\epsilon/2$ using successive disjoint finite sets of primes and divergence of their reciprocal series. Put $G=\prod g_i$. For each prime in $2\prod a_i$, use CRT to choose an exponent $v_p(C)\ge\max_i v_p(a_i)$ congruent to $v_p(a_i)\bmod g_i$ for every $i$. Make $C$ even. Then $C/a_i=t_i^{g_i}$ with positive integer $t_i$. Put

$$
 X=Ct^G,\quad z_i=t_i t^{G/g_i},\quad X-a_i=a_i\prod_{d\mid g_i}\Phi_d(z_i).
$$

Each displayed cyclotomic factor is an integral polynomial in $t$ of degree at most $G\epsilon/2$. Within a fixed $i$ the distinct polynomials are relatively prime over the rationals, since their values at a common complex root would make $z_i$ a primitive root of two different orders. Include all prime divisors of their nonzero pairwise resultants, and all divisors of $2\prod a_i$, in a finite set $F$. If $p\notin F$, its entire exact power in $X-a_i$ divides one factor, hence is $O(t^{G\epsilon/2})\le(X-a_i)^\epsilon$ for large $t$.

Now take $t=T\prod_{p\le Y}p$, where $T$ is a sufficiently divisible fixed product of the primes of $F$. For $p\in F$, ensure $v_p(X)>\max_i v_p(a_i)$; its exponent then stabilizes at $v_p(a_i)$. For every odd $p\mid\prod a_i$, additionally make $v_p(X/2)$ so large that every $u_i=X/2-i$ has at least $v_p(a_i)$ terminal-block carries. Indeed $u_i\equiv-i\bmod p^f$, and if $p^j>2i$, doubling the residue $p^j-i$ supplies a carry. Every $p\le Y$ outside the divisors of the offsets misses every $X-a_i$. The sites $u_i$ comprise a length-$L$ consecutive block starting at $b=X/2-L$. Since $\log b\sim GY$, one may take $c_{L,\epsilon}=1/(2G)$. This leaves only the moving prime tests in $c_{L,\epsilon}\log b<p\le (2b+2L)^\epsilon$. A diagonal choice makes the maximum prime-power exponent relative to the row size tend to zero, while the smallest possible failed prime tends to infinity. [Balog and Wooley, Lemma 2.2, especially its polynomial factorization](https://www.math.purdue.edu/~twooley/publ/1998%20consec.pdf)

Balog and Wooley supply the cyclotomic construction for consecutive smooth integers. The resultant bound controls full prime powers here, and the primorial specialization supplies the logarithmic range of carry tests. Ford and Konyagin supplied the real reciprocal-phase prime sum estimate for central binomial coefficients. Applied to three prime divisors, it gives an independent proof that simultaneous ordinary and half-index successes have positive lower density. The tagged two-site argument also gives positive lower density of actual unit pairs, and of pairs at every other fixed gap. Consecutive blocks of unbounded length would settle the coherent exception. [Three-prime proof](PositiveDensity.md) · [Fixed gaps and the remaining unit-block obstruction](AdjacentHalf.md)
