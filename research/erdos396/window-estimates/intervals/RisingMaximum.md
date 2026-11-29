# The maximal unsquared rising product in a central binomial coefficient

For $a\ge0$ put $C_a=\binom{2a}a$, $W(a,k)=(a+1)\cdots(a+k)$, and define
$$
K(a)=\max\{k\ge0:W(a,k)\mid C_a\},\qquad
K_2(a)=\max\{k\ge0:v_2W(a,k)\le v_2C_a\}.
$$
If $a$ is uniform on $0\le a<H$ and $d=\lfloor\log_2H\rfloor\to\infty$, then for absolute $c,C>0$
$$
\Pr(K\ne K_2)\le C\exp(-c d/\log d),\qquad
\frac{K-\tfrac12d}{\tfrac12\sqrt d}\ \Rightarrow\ N(0,1).
$$
On $H=2^d$ the total variation distance from $\operatorname{Bin}(d,1/2)$ satisfies the same bound. Thus the mean is $d/2+o(d^{-N})$ and the variance $d/4+o(d^{-N})$ for every fixed $N$ along dyadic lengths.

Pomerance's January 27 manuscript, published in *Integers* 26 (2026), A47, proves density one for every coefficient below $1/\log 4$ in front of $\log a$. He isolates the automatic primes $p>2k$ and identifies 2 as the limiting prime. Sothanaphan's January 26 revision gives the same leading range in Appendix Corollary 2 and density-zero survival beyond it in Proposition 1. His Appendix Theorem 3, with $p=2$ set aside in the proof of Corollary 2, also supplies the strict odd-prime margin used for a qualitative origin refinement. The results stated in those two sources concern the leading scale. The Gaussian, exact binary histogram and interval-location formulas below develop that calculation further. This comparison does not establish priority over other work. [Pomerance’s published paper, Theorem 1 and Section 2](https://math.colgate.edu/~integers/aa47/aa47.pdf), [January 27 manuscript, Theorem 1.1](https://math.dartmouth.edu/~carlp/binomrev2.pdf), [Sothanaphan, v5, Appendix Theorem 3, Corollary 2 and Proposition 1](https://arxiv.org/html/2601.07421v5)

## The binary maximum on a complete dyadic interval

Write $s_2(n)$ for the number of ones in the binary expansion. Legendre's identity gives
$$
v_2 W(a,k)=k+s_2(a)-s_2(a+k),\qquad v_2 C_a=s_2(a).
$$
As $W(a,k)$ divides $W(a,k+1)$, the tail event $K_2(a)\ge k$ is exactly $s_2(a+k)\ge k$. Equivalently $a+K_2(a)=\max\{n:v_2(n!)\le a\}$.

For uniform $0\le a<2^d,\ d\ge1$, the histogram of $K_2(a)$ is precisely the $\operatorname{Bin}(d,1/2)$ histogram in counts, with one observation moved from 0 to 2. For $1\le k\le2^d$, translate by $k$. The removed block $[0,k)$ has no integer of digit sum at least $k$. The added block $2^d+[0,k)$ has exactly one such integer for $k=1,2$, and none for $k\ge3$, since $s_2(j)\le k-2$ for $j<k,\ k\ge3$. For $k>2^d,\ k\ge3$ both tails vanish since $a+k<2k\le2^k-1$. Thus the total variation distance of this finite binary law from the usual binomial law is exactly $2^{-d}$.

## The odd primes have room at the binary transition

Fix $0<\epsilon<\log 2/\log 3-1/2$ and $k_+=\lfloor(1/2+\epsilon)d\rfloor$. On **any** interval of $H$ consecutive nonnegative starts, outside a proportion $O_\epsilon(\exp(-c_\epsilon d/\log d))$, all odd primes simultaneously satisfy $v_p W(a,k)\le\kappa_p(a):=v_p C_a$ for every $0\le k\le k_+$. It suffices to test $k_+$.

For $p>2k_+$ this is automatic: if a site $a+i$ has valuation $e\ge1$, the first $e$ Kummer tests on $a$ produce carries, and no other site contributes. For $P<p\le2k_+$ the uniform bound on the stronger squared demand in the companion note applies because $\log H\asymp k_+$. Choose $P$ sufficiently large as in its proof. After the polynomial factor is absorbed, the total exceptional proportion is $O_\epsilon(\exp(-c_\epsilon d/\log d))$. [Uniform growing-prime estimate](AlignedWindowDimension.md)

For each fixed odd $p\le P$, $v_pW\le k_+/(p-1)+\max_i v_p(a+i)$. For every small fixed $\xi>0$, the maximum exceeds $\xi d$ on at most $k_+(p^{-\lfloor\xi d\rfloor}+H^{-1})$ of the interval in proportion. The strict inequality
$$
\frac{1/2+\epsilon}{p-1}<\frac{\log2}{2\log p}\qquad(p\ge3)
$$
is tightest at $p=3$. Take $\xi$ small and $D=\lfloor(1-\xi)\log_p H\rfloor$; the first $D$ digits are uniform up to total variation $p^D/H\le H^{-\xi}$. Partition those digits into disjoint blocks of fixed length $b$. Starting a new carry chain with zero incoming carry in each block gives an independent lower bound for the total carries under uniform digits. One block contributes a variable between $0$ and $b$, of mean at least $b/2-1/(2(p-1))$. Choose $b$ large enough that the strict inequality still holds after the reset losses and the $\xi d$ demand allowance. Hoeffding's inequality gives $O_\epsilon(e^{-c_{p,\epsilon}d})$ for the failed lower bound. Summing over this fixed collection proves the claim.

At the origin $K_2\ge k_+$ requires $s_2(a+k_+)\ge k_+$. For large $H$, the latter interval is inside $[0,2^{d+2})$, and the uniform probability is bounded by four times the corresponding binomial upper-tail probability there. It is $O_\epsilon(e^{-c_\epsilon d})$. All odd primes pass up to $k_+$ off the exceptional set, so $K=K_2$ except with the asserted probability. Fix any one admissible $\epsilon$ to obtain absolute constants. Both maxima are $O(d)$ throughout the origin interval since $s_2(a+k)\ge k$ forces $a+k\ge2^k-1$. The dyadic moment claims now follow.

## Sharp frequency of a nonbinary obstruction at the maximum

With natural logarithms the actual discrepancy has the asymptotic
$$
\Pr_{0\le a<H}(K(a)\ne K_2(a))=
\exp\!\left(-(\log2+o(1))\frac{\log H}{\log\log H}\right).
$$
For the upper bound use $\gamma_p/p\to1/2$ in the proof for the growing primes. Fix $\zeta>0$. Choose $P$ so large that for $p>P$ both $\log(p/\gamma_p)\ge\log2-\zeta$ and $2k_+(\log p)^2/(p-1)\le\zeta\log H$ hold. The per-prime cost is bounded by a polynomial in $d$ times
$$
\exp\!\left(-\frac{\log(p/\gamma_p)\log H-2k_+(\log p)^2/(p-1)}{\log p}\right).
$$
For $p\le2k_+$ this is at most a polynomial times $\exp(-(\log2-2\zeta)\log H/\log(2k_+))$. The polynomial factor absorbs the number of primes as well. The finitely many remaining primes and the binary tail cost $O_{P,\epsilon}(e^{-c_{P,\epsilon}d})$. Since $\log(2k_+)=\log\log H+O(1)$, taking $H\to\infty$ before $\zeta\to0$ gives the upper bound.

For the matching lower bound take $k_-=\lfloor(1/2-\epsilon)d\rfloor$, with the same small fixed $\epsilon>0$. By Bertrand's postulate choose a prime $p\asymp k_-$, $p\le k_-$. It divides $W(a,k_-)$ for every $a$. Put $h=\lfloor\log_p H\rfloor$. In the complete block $0\le a<p^h$, the $((p+1)/2)^h$ digit strings with every digit below $p/2$ satisfy $\kappa_p(a)=0$, so $K(a)<k_-$. These starts occupy a fraction at least $p^{-1}2^{-h}=\exp(-(\log2+o(1))\log H/\log\log H)$ of the origin interval. The probability $K_2<k_-$ is only $O_\epsilon(e^{-c_\epsilon d})$, by the binary lower-tail bound applied to $a+k_-$ in the same containing dyadic interval. Subtracting this smaller probability leaves the asserted lower bound without a digit-independence hypothesis across bases.

## What an arbitrary translated interval sees

Let $I=[A,A+H)$, $d=\lfloor\log_2H\rfloor$, and set
$$
w_m=H^{-1}\lvert I\cap[m2^d,(m+1)2^d)\rvert .
$$
At most three weights are nonzero. Uniformly in $I$ and $0\le k\le k_+$, with $\Phi$ the standard normal cumulative distribution function,
$$
\Pr_I(K\ge k)
=\sum_m w_m\,\Phi\!\left(\frac{d+2s_2(m)-2k}{\sqrt d}\right)
+O_\epsilon(d^{-1/2}).
$$
First replace $K\ge k$ by $K_2\ge k$ using the odd-prime bound. Shifting by $k$ changes the scalar digit-sum tail by at most $k/H$. For a partial block with top prefix $m$, decompose its low-digit interval into maximal aligned dyadic blocks. There are at most two of length $2^{d-j}$ per depth $j$. The low digit sum on such a block has law $t+\operatorname{Bin}(d-j,1/2)$ for some $0\le t\le j$. At $j\le d/2$ its Kolmogorov distance from $\operatorname{Bin}(d,1/2)$ is $O(j/\sqrt d)$ by adjoining $j$ binary digits and bounding the maximal binomial atom. The combined weight of this depth in one prefix is at most $2^{1-j}$; the total weight for $j>d/2$ vanishes exponentially. Summing and using the binomial Berry–Esseen bound proves the formula, including the rounding of the integer threshold. For the origin, the only top prefixes are 0 and 1. It follows that the Kolmogorov distance of the standardized $K$ to the standard normal is $O(d^{-1/2})$ there, using $K\le K_2$ and the exponentially small upper tail past $k_+$. For dyadically aligned translated intervals, there is just one top prefix.

At $\log_2H=2k+s\sqrt{k}+o(\sqrt k)$, the infimum of full unsquared rising acceptance over translations tends to $\Phi(s/\sqrt2)$, realized asymptotically at the origin. The supremum is one for each $H,k$ by the simultaneous CRT construction in the companion note and automatic passage at $p>2k$. For example, choosing high-prefix digit sum of order $\sqrt d$ changes the observed Gaussian at the same interval length.

The full maximum can even differ from the binary maximum **everywhere** in a translated interval. For large $H$, choose $2^b>3H$, $b\ge3$, and $r=2Hb$. There are arbitrarily large $E$ with
$$
A=3^E\equiv 1-2^b\pmod{2^{b+r}}.
$$
Indeed even powers of 3 generate the residues $1\bmod8$ modulo $2^n$, since $v_2(9^{2^j}-1)=3+j$ inductively and this group has size $2^{n-3}$. For $0\le j<H$, the high $r$ binary digits at levels $b,\dots,b+r-1$ of $A+j$ are all ones; the next $H$ factors have valuations $<b$. Thus $K_2(A+j)\ge H$. Choosing $3^E>2H$, the ternary digit $1$ of $3^E$ adds without carry and $\kappa_3(A+j)=\kappa_3(j)\le\log_3(2H)$. The required $v_3(H!)$ exceeds this for large $H$. Consequently $K(A+j)<H$ throughout the interval. These starts concern the all-prime unsquared rising product. The squared rising and ordinary descending windows retain their common large-prime obstruction.

The companion verifier independently checks the exact dyadic histogram through $d=13$. [Finite arithmetic checks](verify_window_dimensions.py)
