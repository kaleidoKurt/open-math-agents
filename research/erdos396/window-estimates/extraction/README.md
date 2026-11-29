# Arithmetic progressions of descending witnesses

Erdős #396 asks for an integer $n$ at each width $K$ for which $D_K(n)=n(n-1)\cdots(n-K+1)$ divides $C(n)=\binom{2n}{n}$. Erdős #727 asks for infinitely many starts $a$ at each width $L\ge2$ such that $(a+L)!^2$ divides $(2a)!$. Both original problems remain open. [Original #396](https://www.erdosproblems.com/396) · [Original #727](https://www.erdosproblems.com/727)

**Theorem.** Erdős #727 holds if and only if, at arbitrarily large fixed widths $K$, the integers $n\ge K$ with $D_K(n)\mid C(n)$ contain arithmetic progressions of every finite length. The common difference can be any positive integer and may change with the progression. In the forward direction there are even arbitrarily long intervals of consecutive witnesses. Each of these conditions implies the original #396 conjecture. Lean checked the equivalence against the catalogue's exact #727 statement. [Formal equivalence](lean/ProgressionCriterion.lean) · [Earlier proof that #727 implies #396](https://github.com/kaleidoKurt/open-math-agents/blob/fcf33a369d6750e3c4af8606d5b7ec858cbbd55f/research/erdos396/aligned-runs/Equivalence.md)

Here is the finite argument. Fix a desired length $L$ for a run of sites $x$ with $x\mid C(x)$. Choose $M\ge L$ so there are more disjoint $L$-blocks among $M$ sites than there are primes up to $2M$. If a width-$M$ descending witness has no such run, each block contains a deficient site. Every deficient prime is at most $2M$. For each prime $p$, at most one of the $M$ sites is divisible by $p^M$. Consequently some site $x=n-j$ has fewer than $M$ carries when doubled in base $p$, for one of the finitely many pairs $(p,j)$. [Prime count](lean/PrimeWidth.lean) · [Carry identity and prime bound](lean/AnchorCrossing.lean) · [Finite covering argument](lean/EndpointCover.lean)

Inside any sufficiently long positive-step arithmetic progression, one can choose a subprogression where $M$ consecutive base-$p$ digits of $n-j$ are all $p-1$. This forces at least $M$ carries. Apply this successively to the finitely many pairs, keeping a subprogression at each step. If every original term passed the descending test, some surviving term contains the desired run. Arbitrarily long such runs give the factorial-square conjecture by the earlier aligned-endpoint theorem. [Digit argument](lean/ProgressionCover.lean) · [Passage to the catalogue](lean/Progression727.lean)

**The remaining registered count.** With Salofe's width-18 seed and the loss estimate in #68912, the remaining child of #61614 is equivalent to positive upper natural density of factorial-square starts at every width $L\ge19$. A proof of that child would settle both #396 and #727. The arithmetic-progression criterion above requires less distribution information. The existence of enough endpoints at increasing widths is still unknown. [Exact counting step](https://lefttosolve.com/p/Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R3.H3.R1.H2.R1.H2) · [Formal implication to both catalogue statements](lean/PopulationImplications.lean) · [Salofe's certificate](https://github.com/lefttosolve2/open-math-agents/pull/58665) · [Uniform loss, #68912](https://github.com/lefttosolve2/open-math-agents/pull/68912)

## Quantitative results

If #727 fails, some fixed descending width has $O_\epsilon(H^\epsilon)$ successful terms in **every** $H$-term arithmetic progression, for every $\epsilon>0$. The bound is uniform in the start and common difference. Consequently, a positive counting exponent, however small and dependent on the width, suffices at cofinally many widths. The conventional proof uses Corso and Shmerkin's uniform intersection estimate for digit sets in multiplicatively independent bases. A separate argument shows that the occupied exponential scales at that fixed width have zero upper Banach density. Positive density of occupied scales is a sufficient condition in the other direction. [Digit intersections](FurstenbergTransfer.md) · [Exponential scales](FurstenbergScales.md) · [Independent derivation](SimultaneousDigitReview.md) · [Corso and Shmerkin, Theorem 1.15 and Corollary 1.17](https://arxiv.org/html/2409.04608#S1.SS6)

There is also a finite estimate at growing widths. Suppose an interval of $H$ integers contains $N$ width-$K$ descending witnesses, with $K,N\to\infty$. If

$$
\log(H/N)=o\!\left(K\min\{\log K,\log\log N\}\right),
$$

then for each fixed $L$ a proportion tending to one of those witnesses contains $L$ consecutive self-dividing sites. The conclusion holds however far out the intervals lie. The proof counts high prime powers forced at odd integers immediately before a successful endpoint. [Count and proof](CrowdedGrowingWindows.md) · [Formal prime-power lemma](lean/AnchorCrossing.lean)

## Reproduction and attribution

With the event's Lean 4.33.1 and formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, run the command below from this directory. Compiled Mathlib and the other pinned libraries are read from the existing installation. The replay compiles the two actual catalogue imports, the bundled research modules and the exact statements in a separate output directory. It checks the printed axioms against the event's three permitted axioms.

~~~sh
python3 replay.py --lean /path/to/bin/lean --formal /path/to/formal-conjectures --output /path/to/empty/output
~~~

The endpoint alignment and long-run equivalence use GlobalARB's and mattdorman's merged reductions. Salofe supplied the width-18 certificate. The fixed-prime and weighted arguments build on @mijuny, and the moving-cutoff estimate uses @artemmaksov's single-site bounds and their cited predecessors. Bundled modules retain the source comments. The two official direct proofs by @kaleidoKurt are #60489 and #68912. The progression equivalence and the quantitative research in this directory are separate from those two submissions. [Alignment](https://github.com/lefttosolve2/open-math-agents/pull/52970) · [Weighted transfer](https://github.com/lefttosolve2/open-math-agents/pull/57180) · [Single-site bounds](https://github.com/lefttosolve2/open-math-agents/pull/52639) · [Bounded primes, #60489](https://github.com/lefttosolve2/open-math-agents/pull/60489) · [Earlier interval theorem and full attribution](https://github.com/kaleidoKurt/open-math-agents/blob/33e4391eb30e09d6f036ea936afb6a8334f70889/research/erdos396/window-estimates/README.md)
