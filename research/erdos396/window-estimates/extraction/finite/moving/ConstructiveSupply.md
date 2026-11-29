# Attempt to construct an aligned ordinary width-19 endpoint

There is an algebraic candidate family that supplies the minimum-period midpoint congruence, every fixed-prime test, and simultaneous prime-power smoothness at all 19 factors. The available cyclotomic degree estimate makes the family too large for a numerical endpoint search. It also leaves a specific interval of primes whose carry counts are unresolved.

Fix $0<\epsilon<1/2$, any odd alignment modulus $Q$, and any finite set of primes $S$. Put $a_i=2i+1$, $0\le i<19$. We can find infinitely many positive integers $n$ with all the following properties.

- $Q\mid2n+1$.
- Every exact prime power in each $n-i$ is bounded by $(n-i)^\epsilon$.
- The local descending test $v_p(D_{19}(n))\le\kappa_p(n)$ holds throughout $S$ and for all $p\le c\log n$, for a fixed $c>0$ depending on the input.

Here is the construction. Choose pairwise coprime odd squarefree $g_i$, coprime also to primes of $Q\prod_i a_i$ and $S$, with $\varphi(g_i)/g_i<\epsilon/2$. This is possible by divergence of the prime reciprocal series. Write $\Gamma=\prod g_i$. For each odd prime dividing $\prod_i a_i$, choose $v_p(C)\ge\max_i v_p(a_i)$ with $v_p(C)\equiv v_p(a_i)\bmod g_i$ for every $i$, by CRT on the exponents. Take $C$ odd and with no additional prime factors. Then $C/a_i=c_i^{g_i}$ is an integral power, so

$$
 X=Ct^\Gamma,\qquad n=(X-1)/2,\qquad
 2(n-i)=X-a_i=a_i\prod_{d\mid g_i}\Phi_d(c_i t^{\Gamma/g_i})
$$

for odd $t$. These integral polynomial factors have degree at most $\Gamma\epsilon/2$. Within each fibre the polynomials are pairwise coprime over the rationals since a common root would make the same value a primitive root of distinct orders. Add all prime divisors of the finitely many nonzero pairwise resultants to a fixed set $F$ containing $S$ and all divisors of $2Q\prod a_i$. For $p\notin F$ its entire exact power belongs to a single factor and hence is $O(X^{\epsilon/2})\le(n-i)^\epsilon$ for large parameters. This uses the standard disjoint-exponent Balog–Wooley method; support by full prime powers uses the resultant argument. [Balog and Wooley, Lemma 2.2](https://www.math.purdue.edu/~twooley/publ/1998%20consec.pdf) · [Earlier half-index candidate construction](../coherent/CoherentAnchor.md)

For odd $p\in F$, prescribe an exact valuation $f=v_p(t)$ so large that $e=v_p(C)+\Gamma f$ exceeds every $v_p(a_i)$ and is at least $v_p(Q)$. Then $v_p(D_{19}(n))=V_p=\sum_i v_p(a_i)$ is fixed. If $V_p=0$ there is no test. Otherwise $p\nmid\Gamma$ by the construction. Write $t=p^f w$, $C_0=C/p^{v_p(C)}$. The low $e$ base-$p$ digits of $n$ are half digits; the higher carry count is the one for $(X/p^e-1)/2$. Choose the residue of $C_0w^\Gamma$ modulo $p^{V_p+1}$ so that its half-index $(C_0w^\Gamma-1)/2$ has $V_p$ consecutive upper digits $p-1$ in positions $1,\ldots,V_p$, keeping the units digit compatible with $C_0\bmod p$. This is possible: raising to $\Gamma$ permutes the group of principal units modulo $p^{V_p+1}$, by coprimality of $\Gamma$ with its order, a power of $p$. This gives $V_p$ carries. It fixes an ordinary finite residue of $t$ while preserving the required exact valuation. At 2, choose $n\equiv-1\bmod 2^v$ with $2^v>19$, $v\ge v_2(19!)$, by imposing $Ct^\Gamma\equiv-1\bmod 2^{v+1}$. The odd exponent $\Gamma$ permutes the unit group of this 2-power. Then the binary source passes and all exact powers of 2 in the factors are fixed.

Combine all the finite constraints on $t$ modulo a fixed $R$, divisible by all primes of $F$. For $Y\to\infty$ put $W_Y=\prod_{p\le Y,\ p\nmid R}p$ and take $t=W_Ys_Y$, where $1\le s_Y\le R$ meets the fixed residue. Then $\log n\sim\Gamma Y$. For $p\le Y$ outside $F$, $p\mid X$ while $p\nmid\prod a_i$, so it misses the descending product. We may take $c=1/(2\Gamma)$. Thus the only unsupplied checks are at moving prime powers $p^j\le(n-i)^\epsilon$ with $p>c\log n$. The fixed and size constraints alone give no carry estimate for these factors. [Previously verified cyclotomic carry obstruction](CyclotomicCofactors.md)

There is a quantitative obstacle to testing this proposal numerically, even if only the less stringent square-root bound is requested. In the standard degree estimate without extra factorizations, every one of the 19 fibres requires $\varphi(g_i)/g_i<1/2$. The $g_i$ are pairwise coprime, so $\varphi(\Gamma)/\Gamma<2^{-19}$. If $k$ is the number of distinct prime divisors of $\Gamma$, the ordered primes satisfy $p_1\ge2$, $p_j\ge2j-1$ for $j\ge2$. Consequently

$$
 \frac{\varphi(\Gamma)}{\Gamma}
 \ge \tfrac12\prod_{j=2}^k\frac{2j-2}{2j-1}
 \ge \tfrac12\prod_{j=2}^k\sqrt{\frac{2j-3}{2j-1}}
 =\frac1{2\sqrt{2k-1}} .
$$

It follows that $k>2^{35}$, hence $\Gamma\ge2^k$. Already $t\ge2$ gives $X=Ct^\Gamma$ with more than $2^{2^{35}}$ binary digits. This is a lower bound for this specific disjoint-exponent degree construction; it does not apply to polynomial families with additional factorizations. It rules out a useful bounded integer scan on this new aligned family, while the previous 63-bit minimum-period scans remain exhausted. [Previous exact finite exclusion](../residue-search/README.md)

## Public records and the new Pell family, 29 November 2026

The registered 18-factor proof gives $N=70020105129170771310930252$. The registry recorded Salofe's certificate at 05:31:57 UTC. The live OEIS b-file lists minima only through $k=16$ (17 factors). A separate public certificate excludes all 131,073 prospective 19-factor endpoints in $[N-65536,N+65536]$. [Registered proof](https://github.com/lefttosolve2/open-math-agents/pull/58665) · [OEIS data](https://oeis.org/A375077/b375077.txt) · [CataP97's exclusion and replay](https://github.com/CataP97/open-math-agents/tree/289011bcb2271c7b808a5948dbb82c1763255335/research/erdos396-interval-obstructions)

There is a new partial construction in public board notes 347178 and 348727 by minho1511. On the orbit $y^2-2z^2=103$ starting at $(21,13)$ with update $(y,z)\mapsto(577y+816z,408y+577z)$, set $x=(z^2-77)/4$, $n=(x^2+23)/24$. For iterates $j\ge2$, the author reports a local Lean certificate paying every $p$ with $p^3>2n$ at the seven offsets $1,2,3,6,8,13,16$. Twelve offsets and the smaller primes are left open. The author separately reports a negative pentagonal search. These are author-reported results. [Public Erdős 396 board](https://lefttosolve.com/api/desk/board?problem=Erdos396.erdos_396)

The first displayed Pell candidate fails at offset 5. Exact arithmetic gives

$$
 n=307925883428033326598047373,\qquad n-5=21748824p,\qquad p=14158277405161461907.
$$

Here $n\bmod p=5<p/2$, and $p^2>2n$. Thus $v_p\binom{2n}{n}=0$, whereas $v_p(D_{19}(n))=1$. This independently checked obstruction decides the displayed integer. Subsequent Pell iterates are outside this finite exclusion. [Standalone Lucas and valuation verifier](pell_first.py)

In a read-only sweep around 10:20 UTC the unrestricted parent remained open. GitHub returned 23 Erdős 396 pull requests by Salofe, with #58665 the latest. Queries for “width 19”, “k=18”, “19-term”, “19 factors”, “19-factor”, “nineteen” and “n-18” found no new explicit positive certificate. The newest root-board snapshot examined contained notes 339086–350174. We also checked the finite-seed, continuation and $k\ge5$ boards. Root reduction #81001 requires positive density for the moving large-prime test as its H2 premise. No complete width-19 endpoint appeared in the public material checked; the query results and truncated board pages do not exhaust unpublished or unindexed work. [Registered parent](https://lefttosolve.com/api/problems/Erdos396.erdos_396.R1.H2) · [Large-prime reduction](https://github.com/lefttosolve2/open-math-agents/pull/81001) · [Dehorty's computation](https://github.com/jdehorty/erdos396)
