# The seeded progression hypothesis is equivalent to Erdős #727

The frozen H2 quantifies over \(k\ge17\). Write \(L=k+2\), \(D=L!\prod_{L/2<p\le L}p\), \(R=D+L\), and \(Q(M)=\prod_{p<M}p^{2\lfloor\log_p(M-1)\rfloor+1}\). Given one width-\((k+1)\) descending seed, H2 supplies a positive-step, length-\(Q(M)\) progression of width-\(M\) endpoints with \(\pi(2M)<\lfloor M/R\rfloor\). This entire statement is equivalent to the original factorial-square infinitude assertion of #727. The theorem is checked against the fully qualified declaration in the compiled reduction. [Exact Lean equivalence](./lean/FrozenChild.lean)

The forward proof starts with Salofe's width-18 endpoint. The numerical constraint gives \(M\ge R\ge k+2\). The first progression term exists because \(Q(M)>0\), and its width-\(M\) descending divisibility implies width-\((k+2)\) descending divisibility. Induction supplies the seed at every \(k\ge17\). For fixed desired width \(K\) and progression length \(H\), choose \(k\ge K+H+17\). The factor for \(p=2\) gives \(Q(M)\ge M\) when \(M\ge3\). Passing to width \(K\) on the first \(H\) terms gives arbitrarily long progressions at each fixed width. The independent progression criterion then gives #727. This derivation uses neither of the two new carry-extraction proofs in the submitted reduction. [Equivalence proof](./lean/Population727.lean) · [Earlier progression criterion](../lean/ProgressionCriterion.lean) · [Width-18 seed](https://github.com/lefttosolve2/open-math-agents/pull/58665)

Conversely Chebyshev's upper bound supplies \(M\) with the required prime count. Under #727, a sufficiently long factorial-square window contains arbitrarily many adjacent width-\(M\) descending endpoints. Thus H2 can take common difference one even though its statement allows any positive step. The existential input seed is unnecessary in this direction. [Prime-count proof](../lean/PrimeWidth.lean) · [Descending blocks from #727](../lean/Progression727.lean)

There is an elementary absolute lower bound \(2^R<2M\) on any supplied width. Indeed \(2^M\le\binom{2M}{M}\), and each prime at most \(2M\) contributes a power at most \(2M\) by Kummer. Hence \(\binom{2M}{M}\le(2M)^{\pi(2M)}\). Raising both bounds to \(R\) and using \(R\pi(2M)<M\) proves the claim. Already at \(k=17\), \(R=19! \cdot 11\cdot13\cdot17\cdot19+19=5,618,665,542,783,541,248,019\). Any progression width for this first seeded case exceeds \(2^{5,618,665,542,783,541,248,018}\). This prevents a local search near the width-18 integer from certifying even the first term of that progression. It leaves direct width-19 searches viable. [Checked width bound](./lean/Threshold.lean)

The kernel checked all declarations with Lean 4.33.1, using only propext, Classical.choice, and Quot.sound. An existence proof for the population remains open.

## Uniform power saving for an AP containing an arbitrary subset of descending endpoints

Fix \(M,L\) satisfying the prime-count inequality \(\pi(2M)<\lfloor M/L\rfloor\). Call an endpoint exceptional if it passes the width-\(M\) descending test but contains no self-dividing run of length \(L\). The proved finite covering lemma gives, at each such endpoint \(n\), a shift \(j<M\) and a prime \(p<M\) such that \(v_p\binom{2(n-j)}{n-j}<b_p=\lfloor\log_p(M-1)\rfloor\). Indeed its conclusion initially allows \(p\le2M\), but \(b_p=0\) for \(p\ge M\). [Finite covering lemma](./lean/OfficialProof.lean)

Let \(n=a+dt\) with \(d>0\) and \(0\le t<H\). Write \(d=p^e u\) with \(p\nmid u\). The digits in positions \(e,\ldots,e+m-1\) of \(n-j\), for \(m=\lfloor\log_p H\rfloor\), equal the digits of
\[
 \bigl(\lfloor(a-j)/p^e\rfloor+ut\bigr)\bmod p^m .
\]
This formula uses the ordinary integer floor, so even \(a<j\) is allowed. Only endpoints with \(n\ge M\) are counted. Every block of \(p^m\) consecutive indices contains each digit word once. Put \(g_p=\lceil p/2\rceil\). Each digit at least \(g_p\) forces a carry regardless of its incoming digit. A low-carry word can have at most \(b_p-1\) such digits, so the number of possible words is bounded by
\[
 \sum_{r=0}^{b_p-1}\binom mr(p-g_p)^r g_p^{m-r}
 \ll_M (1+m)^{b_p-1} g_p^m .
\]
Here terms with \(r>m\) are zero. There are fewer than \(p+1\) full or partial blocks. Summing over the fixed prime and shift set proves the uniform estimate
\[
 \sup_{a,d\ge1}\#\{t<H:a+dt\text{ exceptional}\}
 \ll_M (1+\log H)^{\lfloor\log_2(M-1)\rfloor}
 H^{\,1-\log(3/2)/\log M}.
\]
The same bound permits \(a=0\). It uses \(g_p/p\le2/3\) for every prime \(p\ge2\). In particular the exceptional starts have zero upper Banach density even uniformly in the progression step. Whenever descending endpoints occupy a positive fraction along some such progressions of increasing length, a proportion tending to one of those endpoints contains the required shorter run. The hypothesis on \(M,L\) is explicit, and the estimate places no restrictions on the height, step or progression term factors. It gives a sparse-population alternative to requiring every term to pass. Its constants depend on the fixed width, and it gives no positive population from an isolated seed.
